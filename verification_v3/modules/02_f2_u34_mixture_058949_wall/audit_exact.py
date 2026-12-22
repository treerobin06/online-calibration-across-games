"""Independent source/operation audit. Refuses inexact Python arithmetic."""
from pathlib import Path
import ast, sys, operator
q=Path(__file__).with_name("verify_s34_p2_push.py")
tree=ast.parse(q.read_text())
for n in ast.walk(tree):
    if isinstance(n,ast.Assert) or (isinstance(n,ast.Constant) and type(n.value) in (float,complex)) or (isinstance(n,ast.Name) and n.id in ('float','complex','eval','exec','round')):
        raise RuntimeError("forbidden static construct: "+str(n.lineno))
counts={'div':0,'pow':0}
def safe(a,b,op):
    counts[op]+=1
    if type(a) in (float,complex) or type(b) in (float,complex):
        raise RuntimeError('inexact operand')
    if op=='div':
        if type(a) is int and type(b) is int:raise RuntimeError("would divide integer by integer")
        z=operator.truediv(a,b)
    else:
        if type(b) is not int or (type(a) is int and b<0):raise RuntimeError("non-integer power")
        z=operator.pow(a,b)
    if type(z) in (float,complex):raise RuntimeError("inexact result")
    return z
class T(ast.NodeTransformer):
    def visit_AugAssign(self,n):
        if isinstance(n.op,(ast.Div,ast.Pow)):
            if not isinstance(n.target,ast.Name):raise RuntimeError('unsupported target')
            r=ast.BinOp(ast.Name(n.target.id,ast.Load()),n.op,n.value)
            return ast.copy_location(ast.Assign([n.target],self.visit_BinOp(r)),n)
        return self.generic_visit(n)
    def visit_BinOp(self,n):
        self.generic_visit(n)
        if isinstance(n.op,(ast.Div,ast.Pow)):
            return ast.copy_location(ast.Call(ast.Name('_safe',ast.Load()),[n.left,n.right,ast.Constant('div' if isinstance(n.op,ast.Div) else 'pow')],[]),n)
        return n
tree=ast.fix_missing_locations(T().visit(tree))
sys.argv=[str(q)]
exec(compile(tree,str(q),'exec'),{'__name__':'__main__','__file__':str(q),'_safe':safe})
print("PASS exact-operation audit",counts,"ast.Assert=0 float/complex literals and constructors=0 float/complex arithmetic results=0")
