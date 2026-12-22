# Two sharp obstructions for row-factorized ternary boards

We work in the simultaneous, exact-bucket, vector-l1 game of W17 §1. Write
`W17` and `W24` for the two read-only PROOFS.md files identified in REPORT.md.
All decimal endpoints below are rational enclosures. **Neither obstruction is
a lower bound on the forecasting minimax value.**

## A. An actual request-word theorem (not a relaxation)

Write G_m={(x,y,m-x-y): x,y >=0 integers, x+y<=m}. Use the oriented
directions (1,0), (0,1), (-1,1) in the two displayed coordinates. At a
reached entry, define A+ by requiring, on **each** of its three lines,
that every subsequent request on that line lies strictly ahead of the
entry. A- uses strictly behind. An empty tested subsequence qualifies.
Use the full visible prefix before assessing these probabilities.
Put J_q(m)=sup E sum (P(A+|prefix) P(A-|prefix))^q over finite words on
G_m with arbitrary stopping and finite entry signals, q>=1. Supremum is
over laws, not over single deterministic words; repetitions are allowed.
Let M_q(N) be W17 §2's true scalar pressure on N ordered ranks.

**Theorem A.** For every N>=1,
   
    N M_q(N) <= J_q(256N) <= (256N+1) ceil((256N+1)/N) M_q(N).

The lower bound already holds using **no extra signals on the grid**,
a single chart with third coordinate strictly largest, and exactly N
designated copies of each scalar entry. At those copies the two scalar
suffix events are reproduced pathwise on each line, not merely in
distribution. In particular, taking the cheapest of the three individual
line products gives the same lower bound. Aligned joint survival cannot
buy a power of N either. The result implies the same two-sided growth
comparison at arbitrary mesh sizes, up to absolute constants as N grows,
by monotonicity, integer rounding and the rank-partition argument below.

*Upper bound.* Ignore two directions: each joint event is contained in
the corresponding event on the remaining line. On each horizontal line
use its subword, with the original full prefix supplied at each hit as an
entry signal. It adds no future information at that hit. There are at most
m+1 lines of length at most m+1, so J_q(m)<=(m+1) M_q(m+1). Also
M_q(L)<=ceil(L/N) M_q(N): partition the ranks into consecutive intervals
of length <=N, delete entries outside a given interval, and retain the
full original entry histories at its hits. Deletion can only enlarge each
directional success event; sum the scalar bound over intervals. These
arguments accommodate empty line words and optional termination.

*Lower bound.* Take any finite scalar law on ranks k=0,...,N-1. Set
m=256N, l(x,y)=x+2y and Q=[40N,56N]^2 on the integer grid. Upon entry k
emit once each point of Q on l=144N+2k, in a fixed order. Before this
block, if necessary, encode the scalar entry information (including any
finite auxiliary signal) by repetitions of (N,N) followed by (2N,2N).
Use an injective finite code for the reached scalar entry history, or no
code when no signals are required. These two guard points lie on none of
the three lines through any designated point, since their x, y and x+y
are outside the core ranges. All emissions have positive third coordinate
strictly greater than either of the others. Blocks reveal no future draw.

The N designated points at this entry are

    c_i=(48N+2i, 48N+k-i),     0<=i<N.

On any of the three lines through c_i the unique point at future level k'
is c_i+v 2(k'-k)/l(v). Here l(v)=1,2,1 respectively, so the displacement
is integral, has size at most 2(N-1) in either coordinate, and the point
stays in Q. Its signed displacement has exactly sign(k'-k). The rest of
the current block is off the three lines. All later blocks have exactly
one point on each line; later equal ranks give equality and therefore
fail strict survival, as required. Guards never interfere. At every
designated prefix the scalar history is available, the within-block
position is deterministic given that history, and nothing else about
the future is revealed. Thus the conditional probabilities of the joint
events and of each line's events equal a,b of the scalar entry. Summing
over N copies proves the lower bound, by taking suprema. This is a
finite-law actual grid construction, independent of a Gaussian field.

The same proof works for any fixed symmetric coordinatewise nondecreasing
function of the two directional probabilities in place of (ab)^q
whenever the scalar quantity is finite. In particular it works for a
two-sided probability floor. A prescription that chooses a reference
line after observing the entry prefix does not escape the construction.
A genuine new conditional law, action-dependent alphabet, or an algorithm
that pays only an intersection of *oppositely* oriented signs is not
ruled out. The proof does not equate a per-entry pressure sum with
one coupon per distinct ledger.

## B. Optimal power of the factorized pressure / reserve certificate

Here we define the scope explicitly. We use W17's incidence accounting,
not a conjectured lower estimate M_q(N)>=N^H_q. In the following arrival
and coupon count relaxation, for each fixed shape and chart, take
nonnegative entry weights w on individual cells, base coupons of weight
at most w, and axis coupons of weight at most w and at most one per cell
of each type. Each reference direction is a family of parallel lattice
lines, as in a rectangle or triangular simplex, split into residue
classes, with spacing comparable to at least its tolerance D_i>=1 on
the finest fee b=n. Coarser fee tests have larger spacings. The number R
of ranks of a fiber is its alphabet size, not the number of populated
coupons. A constant number of directions, bounded lattice-coordinate
changes, chart subdivisions of bounded index, and adjacent dyadic shapes
are allowed. On a bulk equal-scale patch of linear size n, a fiber
therefore has at most C max(1,n/min_i D_i) ranks in the charged patch.
Equivalently one can use its full rank count if larger. The shape list
must cover the W17 log-size cube, including its diagonal at dyadic
resolution. Changing aspect ratios elsewhere is allowed. This does not
model a method that *eliminates* its isotropic scale obligation by a
different coloring or a law-dependent exclusion.

Use W17 (30), (33)-(36): at a floor delta comparable to n/M, a reference
fiber with R ranks can supply the upper bounds
R^{H_p} delta^{-2p} for entries/base counts and
R^{H_p} delta^{1-2p} for eligible survival counts on the tested line.
Uniform numerical constants are harmless. H_p=acos(1-1/p)/pi for p>=1;
at the endpoint we even grant the two floor bounds to the relaxation.
A different line can charge the same coupon by its entry count. All
moments, including changes per axis, shape, fee or fiber, can be used,
as can arbitrary nonnegative combinations or simultaneous uses of these
inequalities. Rank intervals may be subdivided; shorter lines incur their
own allowances. Physical per-cell coupon caps, and the total horizon cap
on entry counts, may also be imposed. Every base coupon costs M/D_min
where D_min=min_i D_i, and a finest axis coupon costs n. Equal D is the
actual W17 rule; unequal D is allowed here with the reserve set by the
weakest correction. In the lower witness only one axis fee and the base
fee are needed. No other link between entry probability, true ordered
histories, callbacks on other axes, and the base charge is assumed.
This defines a certificate relaxation on marginal counts, **not** the
payoff matrix of W17. A policy that proves a new relation between those
counts is outside it.

**Theorem B.** The sharp polynomial overhead power in M of this W17
factorized certificate (comparison term T/M retained) is 2+h, where

    q=(1+3h)/2,     cos(pi h)=1-1/q.

Specifically, even the simultaneous marginal inequalities on a single
equal-scale bulk shape admit cost M^{2+h-o(1)}. W17 supplies a matching
uniform upper estimate up to logarithms with its original choice of D.
Consequently balancing the certificate T/M+M^{2+h} cannot certify a
time power below 1-1/(3+h). Adding the third simplicial line as another
marginal test cannot improve the lower witness. This last assertion is
about extra line tests, not the validity of a forecasting transfer on a
new hexagonal or triangular partition.

*Numbers first and saddle choice.* Write eta=-H'_q=1/(pi q sqrt(2q-1)).
Choose x=eta/(2+3eta), s=1-x, n comparable to M^s (round dyadically),
delta comparable to M^{-x}. Then 0<x<1/3 and z0=2x<s. To see how this
scale arises, at D=M^{2x} the entry mass power per residue before
applying the physical cap is the infimum of

    F(p)=(1-3x) H_p + 2px .

It is stationary at q, because 2x=(1-3x)eta. It is its global minimum:
H'_p=-1/(pi p sqrt(2p-1)) is strictly increasing on [1,infinity).
Since 2q=1+3h, F(q)=h+x. Direct intervals:
h lies in (451790309585169,451790309585170)/10^15;
x lies in (86098068,86098069)/10^9. In particular h+4x<1,
strictly, so h+x<1-3x. The per-rank cap is slack at the saddle.
The target overhead would need h<127/291 for exponent 709/1000,
h<23/59 for 141/200 and h<1/3 for 7/10.

*Feasible marginal witness, not just substitution in a fixed formula.*
Fill an interior square of Theta(n^2) attainable cells of one chart
with the same weight. Use just one sign label per cell. Put B equal
to a fixed sufficiently large constant times max(1,n/min_i D_i), so
every residue fiber meets at most B cells. Take (constant normalization
can be reduced)
   
    w = c min(1, inf_{p>=1} B^{H_p-1} delta^{-2p}).

Allocate w of base coupons and w delta of finest coupons on one axis
per cell. One can formally assign both marginal directional probabilities
delta at each charged cell (2delta<=1 for large M). For a fiber meeting
r<=B cells with rank allowance R>=r, its entry weight is at most
c r^{H_p} delta^{-2p} <= c R^{H_p} delta^{-2p} for **every** p: use
r B^{H_p-1}<=r^{H_p}. Its eligible weight is a factor delta smaller.
This also pays the second bound in (30) with p_++p_-=2delta after a
factor two in c. Floor tests at a higher threshold select nothing; a
lower threshold weakens the inequalities. The same check applies to
arbitrary subsets, adjacent-shape fibers with their bounded factors,
and linearly many fibers in each of all three orientations. Empty fibers
carry nothing. Both types of coupons obey their per-cell caps. No
probability independence or ability to realize this whole array by one
word is used. Entry mass is O(n^2), below the relevant horizon
T of order M^{3+h}; the horizon does not cut this witness. Constant
roundings are harmless for the infimum: 2px grows without bound and
(H_p-1)log_M B is uniformly bounded, so for large M a fixed compact
range of p suffices at the minimizer.

Write z=log_M D_min, ignoring bounded-factor rounding. Then the power in
w is
    W(z)=min(0, inf_{p>=1} ((H_p-1)(s-z)_+ + 2px)).
The admissible overhead has power at least
    2s + W(z) + max(1-z, s-x).
In fact these are the two positive mass invoices w M/D_min and w delta n
times Theta(n^2). For z<=z0 the former dominates. Here the two
alternatives in the entry cap give, after adding the base price,
    2s+1-z,     s+1+inf_p (H_p(s-z)+2px).
Both are nonincreasing in z. For z>=z0 the axis price dominates and
W(z) is nondecreasing, including z>=s (singleton saturation).
Thus the lowest exponent occurs at z0, irrespective of shape-dependent
choice of the D_i. At z0, W(z0)=h+x-(1-3x)<0 and substitution gives
exactly 2+h. This positive feasible-array argument is why changing
moments independently, mixing their inequalities, or interpolating
reserve and survival fees cannot fix this accounting interface.
If summing across shapes, one may set all other charged-shape weights
to zero: witnesses on neighboring shapes are reference tests on the same
selected hits in this relaxation, not additional coupons. No cancellation
between nonnegative charges can remove the single-scale witness.

*Upper direction.* W17 Theorem 3, §§8-12, proves the original scheme has
cost O(T/M+M^{2+h} log^2(2T)). More specifically (35)-(38), (28a)-(29)
uniformly upper-bound the marginal invoices themselves after the
high-neighbor selection. At d=2, Ht<1 and the equal-shape branch has
A=1+3h-2q=0. At aspect ratio one the base and own-axis bounds balance at
D comparable to (M/n)^2. The saddle above also has lambda_j=0 in (28a),
so per-shape optimization cannot supply a missing power. The original
family is an allowed upper certificate; constant extra directions used
as optional bounds cannot worsen it. Balancing T/M against M^{2+h} gives
the stated time power. This is optimality of this **positive,
shape-uniform, row-marginal proof interface**; it is not optimality of
every sign-or-descend policy, scalar Gaussian pressure inequality, or
use of Sperner's lemma. The analytic proof, not a finite sweep of p or
D or a numerical optimizer, establishes the continuum quantifiers.

## What would escape

Theorem A is an actual obstruction to dimensional savings from merging
row pressures, even for aligned joint tests and adaptive choice of a
reference row. Theorem B does not convert its model invoices into
obligatory true coupons, nor does Theorem A prove that the Gaussian
upper exponent h is the true scalar pressure exponent. A genuinely
conditional two-stage rule could still show, for example, that large
base invoices and repeated eligible directional hits cannot coexist
at the scale n=M^{1-x}, or that reachable low/high shapes exclude that
scale. This would need a proof on one common history/decoration, not
an independence assumption or another optimization of (35). W24's
linear-cut theorem is specific to its isotropic Gaussian component
account; neither result uses it as a minimax lower bound.
