"""Exact upper bound for five simultaneous rounds on a nine-price dictionary.
Only the upper implication uses a finite dictionary. All comparisons are exact.
"""
from math import gcd
from functools import lru_cache
from collections import Counter

R = 6312385

class Quadratic:
    """(a+b sqrt(R))/d with d positive."""
    __slots__ = ("a", "b", "d")

    def __init__(self, a, b=0, d=1):
        if d == 0:
            raise ZeroDivisionError
        m = gcd(a, b, d)
        if d < 0:
            m = -m
        self.a, self.b, self.d = a//m, b//m, d//m

    def __eq__(self, y):
        return self.a == y.a and self.b == y.b and self.d == y.d

    def __hash__(self):
        return hash((self.a, self.b, self.d))

    def __repr__(self):
        return str((self.a, self.b, self.d))

    def __add__(self, y):
        return Quadratic(self.a*y.d+self.d*y.a, self.b*y.d+self.d*y.b, self.d*y.d)

    def __sub__(self, y):
        return Quadratic(self.a*y.d-self.d*y.a, self.b*y.d-self.d*y.b, self.d*y.d)

    def __mul__(self, y):
        return Quadratic(self.a*y.a+R*self.b*y.b, self.a*y.b+self.b*y.a, self.d*y.d)

    def __truediv__(self, y):
        return Quadratic((self.a*y.a-R*self.b*y.b)*y.d, (self.b*y.a-self.a*y.b)*y.d, self.d*(y.a*y.a-R*y.b*y.b))

    def __lt__(self, y):
        a = self.a*y.d-self.d*y.a
        b = self.b*y.d-self.d*y.b
        if not b:
            return a < 0
        if b > 0:
            return a < 0 and a*a > R*b*b
        return a < 0 or a*a < R*b*b

    def __abs__(self):
        return ZERO-self if self < ZERO else self

ZERO = Quadratic(0)
ONE = Quadratic(1)
LEFT = [ZERO, Quadratic(13, 0, 54), Quadratic(2861, 1, 21528), Quadratic(1, 0, 4)]
PRICES = LEFT + [Quadratic(1, 0, 2)] + [ONE-x for x in reversed(LEFT)]
TARGET = Quadratic(150355421391646127017, -7839042574940151, 88548137135958320912)
ACTIVE = Counter()

def solve(rows):
    best = min(max(a,b) for a,b in rows)
    for a,b in rows:
        if not a < best or not a < b:
            continue
        for c,d in rows:
            if not d < best or not d < c:
                continue
            delta = (b-a)+(c-d)
            t = (c-d)/delta
            mix = t*a+(ONE-t)*c
            if not (ZERO < t < ONE and mix == t*b+(ONE-t)*d):
                raise ValueError('mixture')
            best = min(best, mix)
    return best

@lru_cache(None)
def value(remaining, state):
    ACTIVE[remaining] += 1
    actions = []
    price_ids = range(9) if remaining>1 else sorted({0,8}|{i for i,b in state})
    current = dict(state)
    debt = sum(map(abs,current.values()),ZERO)
    for i in price_ids:
        entry = current.get(i,ZERO)
        children = []
        for y in (ZERO,ONE):
            new = entry+y-PRICES[i]
            if remaining==1:
                children.append(debt-abs(entry)+abs(new))
                continue
            update = current.copy()
            if new == ZERO:
                update.pop(i,None)
            else:
                update[i] = new
            children.append(value(remaining-1, tuple(sorted(update.items()))))
        actions.append(tuple(children))
    return solve(actions)

if __name__ == "__main__":
    actual = value(5,())
    if actual != TARGET:
        raise ValueError((actual,TARGET))
    print("PASS nine-price upper bound",actual,dict(ACTIVE))
