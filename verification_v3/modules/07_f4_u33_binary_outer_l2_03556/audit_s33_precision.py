#!/usr/bin/env python3
"""Independent AST numeric audit of the actual verifier, including its tamper suite."""
import ast
import builtins
from collections import Counter
from pathlib import Path
import sys
from fractions import Fraction

src=Path(__file__).with_name("verify_s33_outer_l2_p2.py")
tree=ast.parse(src.read_text())
bad=[n for n in ast.walk(tree) if isinstance(n,ast.Assert) or
     (isinstance(n,ast.Constant) and type(n.value) in (float,complex)) or
     (isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id in ("float","complex","eval","exec"))]
if bad: raise RuntimeError("unsafe numeric AST at "+str(bad[0].lineno))
counts=Counter()
def checked(x,kind,line):
    if type(x) in (float,complex):
        raise RuntimeError("inexact value at "+str(line))
    counts[kind]+=1
    return x
class Wrap(ast.NodeTransformer):
    def visit(self,node):
        result=super().visit(node)
        if isinstance(result,(ast.BinOp,ast.UnaryOp,ast.Call)):
            kind=type(result).__name__
            return ast.copy_location(ast.Call(func=ast.Name(id="checked",ctx=ast.Load()),
                args=[result,ast.Constant(value=kind),ast.Constant(value=result.lineno)],keywords=[]),result)
        return result
new=ast.fix_missing_locations(Wrap().visit(tree))
env={"__file__":str(src),"__name__":"__main__","checked":checked}
exec(compile(new,str(src),"exec"),env)
print("AST_ASSERT=0 FLOAT_LITERALS=0 COMPLEX_LITERALS=0 INEXACT_CONSTRUCTORS=0")
print("RUNTIME_NONEXACT=0 checks",sorted(counts.items()))
