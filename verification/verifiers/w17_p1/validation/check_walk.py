#!/usr/bin/env python3
"""Exact finite slide enumeration, before any excursion or stack formula."""
from functools import cache
from fractions import Fraction as F
from itertools import product
from collections import defaultdict


def need(cond, msg):
    if not cond:
        raise ArithmeticError(msg)


def test(radius):
    @cache
    def after_lowering(slopes, pos, choice):
        if choice == 1:
            while pos < radius and slopes[pos] > 0:
                pos += 1
        else:
            while pos > 0 and slopes[pos-1] < 0:
                pos -= 1
        if pos == 0 or pos == radius:
            return F(int(pos == radius))
        need(slopes[pos-1:pos+1] == (1,-1), "nonpeak")
        new = slopes[:pos-1]+(-1,1)+slopes[pos+1:]
        return (after_lowering(new,pos,1)+after_lowering(new,pos,-1))/2

    total = F(0)
    for profile in product((-1,1), repeat=radius-1):
        found = after_lowering((1,)+profile,0,1)/2
        dp = {0:1}
        upper = 0
        for step in profile:
            upper += step
            nxt = defaultdict(int)
            for p, weight in dp.items():
                for jump in (-1,1):
                    if p+jump <= upper:
                        nxt[p+jump] += weight
            dp = nxt
        target = F(sum(dp.values()), 1 << radius)
        need(found == target, (radius,profile,found,target))
        total += found
    mean = total/(1 << (radius-1))
    need(radius*mean**2 <= 1, "tail bound")
    states = after_lowering.cache_info().currsize
    after_lowering.cache_clear()
    return states,mean


if __name__ == "__main__":
    total = 0
    for n in range(1,14):
        states,average = test(n)
        total += 1 << (n-1)
        print("radius",n,"profiles",1 << (n-1),"states",states,"mean",average)
    print("PASS",total,"right profiles and their left reflections")
