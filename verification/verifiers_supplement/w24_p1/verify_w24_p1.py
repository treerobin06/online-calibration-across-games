#!/usr/bin/env python3
"""Read-only certificate replay; no generator, numerical libraries or external files required."""
import copy
import itertools
import json
import sys
from fractions import Fraction as F
from pathlib import Path

class Invalid(Exception):
    pass

def need(ok, code):
    if not ok:
        raise Invalid(code)

def reject_real(_):
    raise Invalid("nonrational_json")

def frac(x):
    need(type(x) in (str,int), "rational_token")
    return F(x)

def int_eq(x,n,tag):
    need(type(x) is int and x==n,tag)

def inner(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b,strict=True))

def det(a,b):
    return a[0]*b[1]-a[1]*b[0]

def vec(x):
    need(type(x) is list and len(x)==3 and all(type(v) is int for v in x),"integer_triple")
    return tuple(x)

def rat_vec(x):
    return tuple(map(frac,x))

def verify(d):
    need(d["verdict"]=="OUTCOME_B_SCOPED_OBSTRUCTION" and all(d[k] is False for k in
         ("outcome_A","calibration_lower_bound","all_joint_mechanisms_excluded")),"scope")
    w=d["word"]; e=w["expected"]; m=w["M"]; gs=w["groups"]; n=len(gs)
    need(type(m) is int and m>0 and not (m & (m-1)), "dyadic_mesh")
    int_eq(w["n_star"],32,"nstar")
    int_eq(w["D"],16*w["n_star"],"correction_parameter")
    int_eq(w["b"],m,"terminal_scale")
    int_eq(w["step"],8*w["D"],"family_step")
    int_eq(m,512*w["step"]*n,"family_scale")
    need(1<=n<=10,"finite_replay_size")
    q=frac(w["q"]); need(q==2,"finite_pressure_exponent")
    tol=F(4*w["D"]*m,w["b"])
    def point(raw):
        a=vec(raw)
        need(min(a)>0 and sum(a)==m and a[2]>max(a[:2]),"interior_pivot3")
        return a
    guards=tuple(map(point,w["guards"]))
    need(len(guards)==3,"guard_count")
    v,u=sub(guards[1],guards[0]),sub(guards[2],guards[0]); ar=det(v,u)
    need(ar!=0,"guard_area")
    centers=[]; branches=[]; weights=[]
    for group in gs:
        c=point(group["center"]); centers.append(c); h=sub(c,guards[0])
        b1,b2=F(det(h,u),ar),F(det(v,h),ar); lamb=(1-b1-b2,b1,b2)
        need(all(x>0 for x in lamb),"strict_hull")
        radius=frac(e["global_slack_radius"])
        need(radius==F(m,16) and radius>tol,"barrier_slack")
        for l in range(3):
            edge=sub(guards[(l+1)%3],guards[l]); rel=sub(c,guards[l])
            squared=F(inner(edge,edge)*inner(rel,rel)-inner(edge,rel)**2,inner(edge,edge))
            need(squared>=radius**2,"guard_ball")
        need(rat_vec(group["guard_barycentric"])==lamb,"barycentric_certificate")
        need(all(sum(l*p[j] for l,p in zip(lamb,guards,strict=True))==c[j] for j in range(3)),"hull_identity")
        bs=group["branches"]; need(len(bs)==2,"binary_fork")
        ww=tuple(frac(x["weight"]) for x in bs)
        need(all(x>0 for x in ww) and sum(ww)==1,"law_weights")
        weights.append(ww)
        bb=tuple(tuple(map(point,x["letters"])) for x in bs)
        need(all(len(z)==3 for z in bb),"three_moves")
        branches.append(bb)
    need(len(set(centers))==n,"distinct_centers")
    # Each axis is defined by its fixed barycentric coordinate and a rank
    # increasing along e1-e2, e2-e3, e3-e1 respectively.
    axes=((2,0),(0,1),(1,2))
    hist={}; leaf_total=F(0); K=0
    for mask in itertools.product(range(2),repeat=n):
        law=F(1); seq=[]
        for i,bit in enumerate(mask):
            law*=weights[i][bit]; seq.append(centers[i]); seq.extend(branches[i][bit])
        seq.extend(guards); leaf_total+=law; K+=1
        need(all(a!=b for a,b in zip(seq,seq[1:])),"adjacent_distinct")
        int_eq(e["word_length"],len(seq),"word_length")
        for i,c in enumerate(centers):
            k=4*i
            # Actual visible prefix (not just latent coin labels). Aggregate all
            # later completions before taking conditional probabilities.
            key=tuple(seq[:k+1])
            if key not in hist:
                hist[key]=[F(0),[[F(0),F(0)] for _ in axes]]
            node=hist[key]; node[0]+=law
            for j,(fixed,rank) in enumerate(axes):
                ds=[p[rank]-c[rank] for p in seq[k+1:] if p[fixed]==c[fixed]]
                need(len(ds)==1,"unique_nonempty_return")
                need(abs(ds[0])>tol,"crosses_tolerance")
                for sgn,slot in [(1,0),(-1,1)]:
                    if all(sgn*x>=-tol for x in ds):
                        node[1][j][slot]+=law
    need(leaf_total==1,"terminal_mass")
    int_eq(e["axes"],len(axes),"axis_count")
    int_eq(e["leaves"],K,"leaf_count")
    int_eq(e["marked_prefixes"],len(hist),"prefix_count")
    # Positive barycentric identity and nonzero area already imply that
    # no nontrivial closed halfplane contains all three guards from a center.
    need(e["all_bad_halfspaces"] is True and frac(e["global_side_prob"])==0,"halfplane_conclusion")
    side=frac(e["side_prob"]); need(side==F(1,2),"claimed_fairness")
    total=[F(0),F(0),F(0)]
    for mass,axis_mass in hist.values():
        for j,(pa,pb) in enumerate(axis_mass):
            a,b=pa/mass,pb/mass
            need(a==b==side,"conditional_fork")
            total[j]+=mass*(a*b)**q.numerator
    need(all(x==frac(e["pressure_each_axis"]) for x in total),"axis_pressure")
    need(sum(total)==frac(e["pressure_three_axes"]),"three_axis_pressure")
    gg=d["gaussian"]
    need(frac(gg["H"])==F(1,3),"finite_hurst")
    a,z=vec(gg["tangent"]),vec(gg["normal_offset"])
    need(sum(a)==sum(z)==0 and inner(a,a)>0 and inner(z,z)>0,"nonzero_tangent_plane")
    need(inner(a,z)==0,"parallel_rows")
    c0=centers[0]
    for sign in [-1,1]:
        for k in [0,1]:
            t=tuple(c0[j]+sign*z[j]+k*a[j] for j in range(3)); point(list(t))
            need(sign*inner(sub(t,c0),z)>0,"strict_open_side")
    ratio=F(4*inner(z,z),inner(a,a))
    need(ratio==frac(gg["separation_over_length_sq"]),"squared_aspect")
    h=frac(gg["claimed_correlation_lower"]); rho=frac(gg["w17_rho"])
    # At H=1/3, cos(pi H)=1/2, hence q=1/(1-rho)=2.
    need(rho==F(1,2) and frac(gg["q"])==1/(1-rho),"w17_constant")
    need(rho<h<1 and ratio < (1-h)**3,"cube_lower_witness")
    ex=d["excursion"]; base=tuple(map(point,ex["anchors"]))
    need(len(base)>0,"patch_count")
    int_eq(ex["cut_coordinate"],0,"cut_axis")
    cut=frac(ex["cut_twice"])/2
    mate=vec(ex["mate_offset"]); origin=(0,0,0)
    directions=set(itertools.permutations((-1,0,1)))
    need(mate in directions,"neighbor_mate")
    add=lambda a,b:tuple(x+y for x,y in zip(a,b,strict=True))
    boundary={add(v,t) for v in [origin,mate] for t in directions}-{origin,mate}
    named=tuple(map(vec,ex["exterior_neighbor_offsets"]))
    need(len(named)==len(set(named)) and set(named)==boundary,"complete_neighbor_ring")
    int_eq(ex["expected_exterior_per_pair"],len(boundary),"ring_count")
    y0,y1=rat_vec(ex["shift_interval"]); mb=rat_vec(ex["mate_box"]); eb=rat_vec(ex["exterior_box"])
    need(0<y0<y1 and y1-y0>=1,"shift_mass")
    need(mb[0]<mb[1] and mb[0]+y0>0,"mate_positive")
    need(eb[0]<eb[1] and eb[1]+y1<0,"ring_negative")
    seen=set()
    for a0 in base:
        pair={a0,add(a0,mate)}
        need(min(t[0] for t in pair)<cut<max(t[0] for t in pair),"crosses_separator")
        patch=pair|{add(a0,x) for x in boundary}
        for t in patch: point(list(t))
        need(not seen.intersection(patch),"distinct_patches")
        seen.update(patch)
    int_eq(ex["expected_crossing_islands"],len(base),"island_count")
    fg=ex["finite_graph"]; small=fg["M"]
    need(type(small) is int and 2<=small<=160,"finite_graph_size")
    mesh={(i,j,small-i-j) for i in range(small+1) for j in range(small-i+1)}
    sidecut=frac(fg["cut_twice"])/2
    pp,bg=frac(fg["pair_height"]),frac(fg["background_height"])
    need(pp>bg,"graph_levels")
    chosen=set()
    for x in fg["anchors"]:
        a0=vec(x); chosen.update((a0,add(a0,mate)))
    need(chosen<=mesh,"small_mesh_points")
    def comps(S):
        rem=set(S);result=[]
        while rem:
            first=rem.pop(); stack=[first]; C={first}
            while stack:
                t=stack.pop()
                for v in directions:
                    v1=add(t,v)
                    if v1 in rem:rem.remove(v1);C.add(v1);stack.append(v1)
            result.append(C)
        return result
    def count(U):
        X=0;J=0
        for C in comps(U):
            if any(0 in t for t in C):continue
            l={t for t in C if t[0]<sidecut};r=C-l
            X+=int(bool(l) and bool(r))
            J+=len(comps(l))+len(comps(r))-1
        return X,J
    # Enumerate all three distinct sign strata of the *whole* finite mesh.
    need(count(set())==(0,0) and count(mesh)==(0,0),"tails_zero")
    countx,countj=count(chosen);span=pp-bg
    massx,massj=span*countx,span*countj
    need(massx==frac(fg["expected_integrated_crossings"]),"graph_crossings")
    need(massj==frac(fg["expected_integrated_merge_defect"]),"graph_merge")
    need(span==frac(fg["expected_span"]) and massj>span,"graph_span")
    return f"graph_integrals={massx},{massj} graph_span={span} islands={len(base)} exterior_per_pair={len(boundary)} shift_length={y1-y0} leaves={K} marked_prefixes={len(hist)} axes={len(axes)} side={side} global=0 pressure_each={total[0]} pressure_sum={sum(total)} squared_aspect={ratio} corr>{h}>{rho}"

def mutations():
    raw=[
      ("wrong_outcome",("outcome_A",),True,"scope"),
      ("overclaimed_minimax",("calibration_lower_bound",),True,"scope"),
      ("universal_no_go",("all_joint_mechanisms_excluded",),True,"scope"),
      ("nondyadic",("word","M"),8388607,"dyadic_mesh"),
      ("nstar_wrong",("word","n_star"),16,"nstar"),
      ("D_wrong",("word","D"),511,"correction_parameter"),
      ("b_wrong",("word","b"),1024,"terminal_scale"),
      ("step_wrong",("word","step"),2048,"family_step"),
      ("q_wrong",("word","q"),"3","finite_pressure_exponent"),
      ("zero_length",("word","expected","word_length"),0,"word_length"),
      ("omit_ternary_axis",("word","expected","axes"),2,"axis_count"),
      ("wrong_leaf_count",("word","expected","leaves"),15,"leaf_count"),
      ("wrong_prefix_count",("word","expected","marked_prefixes"),16,"prefix_count"),
      ("halfplane_survives",("word","expected","global_side_prob"),"1/2","halfplane_conclusion"),
      ("no_convex_obstruction",("word","expected","all_bad_halfspaces"),False,"halfplane_conclusion"),
      ("fairness_misquoted",("word","expected","side_prob"),"1/3","claimed_fairness"),
      ("inflate_axis",("word","expected","pressure_each_axis"),"1","axis_pressure"),
      ("inflate_sum",("word","expected","pressure_three_axes"),"3/2","three_axis_pressure"),
      ("hull_coeff_wrong",("word","groups",0,"guard_barycentric",1),"0","barycentric_certificate"),
      ("bad_mass",("word","groups",0,"branches",0,"weight"),"2/3","law_weights"),
      ("inflate_slack",("word","expected","global_slack_radius"),8388608,"barrier_slack"),
      ("wrong_integral_N",("excursion","finite_graph","expected_integrated_crossings"),"7","graph_crossings"),
      ("wrong_integral_J",("excursion","finite_graph","expected_integrated_merge_defect"),"7","graph_merge"),
      ("wrong_graph_span",("excursion","finite_graph","expected_span"),"14","graph_span"),
      ("wrong_cut",("excursion","cut_twice"),9,"crosses_separator"),
      ("nonneighbor_pair",("excursion","mate_offset"),[2,0,-2],"neighbor_mate"),
      ("ring_size",("excursion","expected_exterior_per_pair"),6,"ring_count"),
      ("positive_ring",("excursion","exterior_box"),["-4","-1"],"ring_negative"),
      ("negative_mate",("excursion","mate_box"),["-2","1/4"],"mate_positive"),
      ("thin_shift",("excursion","shift_interval"),["1","3/2"],"shift_mass"),
      ("fake_islands",("excursion","expected_crossing_islands"),5,"island_count"),
      ("field_H_wrong",("gaussian","H"),"1/2","finite_hurst"),
      ("zero_tangent",("gaussian","tangent"),[0,0,0],"nonzero_tangent_plane"),
      ("off_plane",("gaussian","normal_offset"),[1,1,-1],"nonzero_tangent_plane"),
      ("skew_direction",("gaussian","normal_offset"),[1,0,-1],"parallel_rows"),
      ("wrong_variogram",("gaussian","separation_over_length_sq"),"3/1024","squared_aspect"),
      ("wrong_decoupling",("gaussian","w17_rho"),"1/3","w17_constant"),
      ("wrong_dual_q",("gaussian","q"),"3","w17_constant"),
      ("overclaimed_corr",("gaussian","claimed_correlation_lower"),"9/10","cube_lower_witness"),
    ]
    for name,path,value,tag in raw:
        def change(doc,p=path,v=value):
            z=doc
            for key in p[:-1]:z=z[key]
            z[p[-1]]=v
        yield name,change,tag
    def guard_flat(d):
        z=d["word"]["guards"]; z[2]=z[1][:]
    def center_on_edge(d):
        w=d["word"]; w["groups"][0]["center"]=w["guards"][0][:]
    def swap_fork(d):
        z=d["word"]["groups"][0]["branches"]; z[1]["letters"]=copy.deepcopy(z[0]["letters"]); z[1]["letters"][0][0]-=1; z[1]["letters"][0][1]+=1
    def biased(d):
        z=d["word"]["groups"][0]["branches"]
        z[0]["weight"]="1/4";z[1]["weight"]="3/4"
    def too_near(d):
        w=d["word"];g=w["groups"][0];z=g["branches"][0]["letters"][0]
        z[0]=g["center"][0]-2048;z[1]=g["center"][1]+2048
    def miss_row(d):
        z=d["word"]["groups"][0]["branches"][0]["letters"][0];z[1]+=1;z[2]-=1
    def second_return(d):
        g=d["word"]["groups"][0];z=g["branches"][0]["letters"];z[1]=z[0][:]
        z[1][0]+=1;z[1][1]-=1
    def negative_price(d):
        g=d["word"]["groups"][1];z=g["branches"][0]["letters"][0];z[1]+=z[0]+1;z[0]=-1
    def short_edge(d):
        g=d["gaussian"];g["tangent"]=[4,-4,0];g["separation_over_length_sq"]="3/4"
    def open_ring(d):
        d["excursion"]["exterior_neighbor_offsets"].pop()
    def shared_patch(d):
        a=d["excursion"]["anchors"];a[1]=a[0][:]
    for item in [("missing_ring_neighbor",open_ring,"complete_neighbor_ring"),("overlap_patches",shared_patch,"distinct_patches"),("collinear_guards",guard_flat,"guard_area"),("boundary_center",center_on_edge,"strict_hull"),
        ("same_side_daughters",swap_fork,"conditional_fork"),("biased_fair_fork",biased,"conditional_fork"),
        ("return_at_tolerance",too_near,"crosses_tolerance"),("leave_return_row",miss_row,"unique_nonempty_return"),
        ("extra_return",second_return,"unique_nonempty_return"),("illegal_simplex_letter",negative_price,"interior_pivot3"),
        ("tangent_too_short",short_edge,"cube_lower_witness")]:
        yield item

def main():
    need(len(sys.argv)<=2,"usage")
    path=Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).with_name("RESULT.json")
    data=json.loads(sys.stdin.read() if str(path)=="-" else path.read_text(encoding="utf-8"),parse_float=reject_real,parse_constant=reject_real)
    stats=verify(data); names=[]
    for name,edit,expected in mutations():
        damaged=copy.deepcopy(data);edit(damaged)
        try:
            verify(damaged)
        except Invalid as err:
            need(str(err)==expected,"unexpected_control_"+name+"_"+str(err))
        else:
            raise Invalid("accepted_control_"+name)
        names.append(name)
    need(len(names)==len(set(names)) and len(names)>=20,"control_count")
    print("VERDICT=PASS_FINITE_WITNESSES")
    print(stats)
    print("negative_controls_rejected="+str(len(names))+"/"+str(len(names)))
    print("controls="+",".join(names))

if __name__=="__main__":
    try: main()
    except (Invalid,KeyError,IndexError,TypeError,ValueError,ZeroDivisionError,OSError) as cause:
        print("VERDICT=FAIL: "+str(cause),file=sys.stderr);sys.exit(1)
