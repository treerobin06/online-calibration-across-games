"""Run live + tamper tests in this designated folder only; no persistent file mutations."""
import ast
import copy
import json
import hashlib
import shutil
from fractions import Fraction
from pathlib import Path
import subprocess
import sys
import tempfile

BASE=Path(__file__).resolve().parent
def check(ok,msg):
    if not ok:raise ValueError(msg)
def run(args):
    p=subprocess.run([sys.executable,*args],cwd=BASE,capture_output=True,check=False)
    return p.returncode,p.stdout,p.stderr
def main():
    named=BASE/'verify_s7.py'; tree=ast.parse(named.read_text())
    check(not any(isinstance(x,ast.Assert) or (isinstance(x,ast.Constant) and isinstance(x.value,float)) or (isinstance(x,ast.Name) and x.id=='float') for x in ast.walk(tree)),'inexact arithmetic or disabled check')
    class Audit(ast.NodeTransformer):
        def visit_BinOp(self,node):
            self.generic_visit(node)
            if isinstance(node.op,ast.Div):
                return ast.copy_location(ast.Call(ast.Name('_divcheck',ast.Load()),[node.left,node.right],[]),node)
            return node
    def exactdiv(l,r):
        val=l/r
        check(isinstance(val,(Fraction,Path,int)), 'non-exact quotient')
        return val
    ns={'__file__':str(named),'__name__':'quottest','_divcheck':exactdiv}
    exec(compile(ast.fix_missing_locations(Audit().visit(tree)),str(named),'exec'),ns)
    clean=json.loads((BASE/'RESULT.json').read_text())
    check(ns['result']()==clean,'instrumented direct check')
    print('AST: 0 floating constants/casts; 0 assert statements; exercised divisions return exact values/paths.')
    good=run(['-B',str(named)])
    check(good==run(['-B','-O',str(named)]) and good[0]==0,'live runs differ or failed')
    print(good[1].decode().rstrip());print('LIVE -B and -B -O: identical return code (0), stdout, stderr.')
    trials=[
      ('forged K3 exponent',('multiclass','attained_lower'),'53/100'),
      ('incorrect shell resolution',('multiclass','log2_H'),80346),
      ('incorrect dimension gain',('multiclass','grid_r_3_2','5','new'),'13/24'),
      ('binary game overclaim',('binary_correlated','new_game_bound'),True),
      ('wrong numeric pressure cap',('binary_correlated','other_profiles_upper'),'97/100'),
      ('missing degenerate class',('binary_continuous_walks','boundary_profiles_symbolic'),52),
      ('unverified transport improvement',('binary_transport','interpolation_improvement'),True),
      ('corrupt proof digest',('files_sha256','PROOFS.md'),'0'*64)]
    with tempfile.TemporaryDirectory(dir=BASE,prefix='.s7-negative-') as tmp:
        f=Path(tmp)/'result.json'
        for label,keys,val in trials:
            obj=copy.deepcopy(clean); node=obj
            for k in keys[:-1]: node=node[k]
            node[keys[-1]]=val; f.write_text(json.dumps(obj))
            bad=run(['-B',str(named),str(f)])
            check(bad==run(['-B','-O',str(named),str(f)]) and bad[0]==1 and b'FAIL' in bad[2],label)
            print('TAMPER RC=1 both modes: '+label)
        # Mutate actual arithmetic/strict guards, and reseal the digest so a hash mismatch
        # cannot masquerade as rejection by the mathematical checker.
        d=Path(tmp)/'algorithm'; d.mkdir()
        for nm in ('REPORT.md','PROOFS.md','scout_search.py','test_s7.py'):
            shutil.copyfile(BASE/nm,d/nm)
        for label,old,new,expected in (
            ('dyadic type width', 'hi=(N-1).bit_length();', 'hi=(N-1).bit_length()+1;', b'type coordinates'),
            ('strict suffix replaced by weak', 'if all(x>k[-1] for x in z[j+1:])', 'if all(x>=k[-1] for x in z[j+1:])', b'prefix reflection')):
            src=named.read_text(); check(src.count(old)==1,label)
            edited=d/'verify_s7.py'; edited.write_text(src.replace(old,new))
            obj=copy.deepcopy(clean); obj['files_sha256']['verify_s7.py']=hashlib.sha256(edited.read_bytes()).hexdigest()
            (d/'RESULT.json').write_text(json.dumps(obj))
            bad=run(['-B',str(edited)])
            check(bad==run(['-B','-O',str(edited)]) and bad[0]==1 and expected in bad[2],label)
            print('RESEALED CODE MUTATION RC=1 both modes: '+label+' ('+expected.decode()+')')
    print('PASS 8/8 record tampers + 2/2 resealed code mutations; original artifacts unchanged.')
if __name__=='__main__':
    main()
