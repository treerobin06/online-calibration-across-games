"""Both optimizer modes, dynamic exact division, independent probes, and forced failures."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import ast
import hashlib
import json
import subprocess
import sys

here=Path(__file__).resolve().parent
def need(ok,label):
    if not ok:raise RuntimeError(label)
def run(path, optimized, *args):
    cmd=[sys.executable,'-B']+(['-O'] if optimized else [])+[str(path),*map(str,args)]
    return subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.PIPE,cwd=here)
def main():
    v=here/'verify_s14.py';r=here/'RESULT.json';source=v.read_text()
    baseline=run(v,False);other=run(v,True)
    need(baseline.returncode==other.returncode==0 and baseline.stdout==other.stdout and baseline.stderr==other.stderr==b'','mode parity')
    print('PASS -B == -B -O: RC=0 bytes=%d sha256=%s'%(len(baseline.stdout),hashlib.sha256(baseline.stdout).hexdigest()))
    probes=[run(here/'test_probe.py',opt) for opt in (False,True)]
    need(all(t.returncode==0 for t in probes) and probes[0].stdout==probes[1].stdout,'probe parity')
    print(probes[0].stdout.decode().strip())
    original=json.loads(r.read_text())
    with TemporaryDirectory(dir=here) as d:
        d=Path(d)
        for key,value in [('m',65535),('l',6703),('digit_base_log2',90054),('attained_k3_r32','13/25'),('r1_new_record','13/20'),('r32_padded_cap_strict','51/100')]:
            bad=deepcopy(original);bad['certificate'][key]=value;p=d/(key+'.json');p.write_text(json.dumps(bad))
            for opt in (False,True):
                cp=run(v,opt,p);need(cp.returncode!=0 and b'certificate differs' in cp.stderr,'negative '+key)
            print('REJECT altered record:',key,'both modes')
        for name,old,new,expect in [
            ('no_rotation','now=vecs(row,a)','now=vecs(row,0)',b'conditional positive-coordinate guard'),
            ('remove_left_buffer','mid=tuple(x+f+n for x in C)','mid=tuple(x+f for x in C)',b'conditional positive-coordinate guard'),
            ('reverse_grid_side','if root[i]==side and subs[i][j]==side:','if root[i]!=side and subs[i][j]==side:',b'grid side'),
        ]:
            need(source.count(old)==1,name+' mutation target');p=d/(name+'.py');p.write_text(source.replace(old,new))
            for opt in (False,True):
                cp=run(p,opt,r);need(cp.returncode!=0 and expect in cp.stderr,name+' not killed: '+cp.stderr.decode()[-300:])
            print('REJECT altered implementation:',name,'both modes')
        class Div(ast.NodeTransformer):
            def visit_BinOp(self,node):
                self.generic_visit(node)
                if isinstance(node.op,ast.Div):
                    return ast.copy_location(ast.Call(func=ast.Name(id='_checked_div',ctx=ast.Load()),args=[node.left,node.right],keywords=[]),node)
                return node
        checked=Div().visit(ast.parse(source))
        prefix='from fractions import Fraction as _F\n_count=0\ndef _checked_div(a,b):\n global _count\n v=a/b\n if type(v) is not _F: raise TypeError("division not a Fraction")\n _count+=1\n return v\n'
        # check_source inspects this transformed file too, so it still rejects decimal literals/constructors.
        p=d/'divcheck.py';p.write_text(prefix+ast.unparse(checked)+'\nif not _count: raise RuntimeError("no divisions")\nprint("CHECKED_FRACTION_DIVISIONS",_count)\n')
        cp=run(p,True,r)
        need(cp.returncode==0 and cp.stdout.startswith(baseline.stdout), 'exact division runtime: '+cp.stderr.decode()[-300:])
        print(cp.stdout.decode().strip().splitlines()[-1])
    print('PASS nine isolated negative controls; 18 nonzero exits; no reference files changed.')
if __name__=='__main__':main()
