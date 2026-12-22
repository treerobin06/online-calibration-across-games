# A critical polylogarithmic comparison for exact-bucket binary calibration

## Theorem and information model

Set \(L(t)=1+\lfloor\log_2t\rfloor\). In simultaneous play, the current private point \(p_t\in[0,1]\) and current bit \(y_t\) are chosen without seeing one another. Private tapes are independent. The loss at the known horizon \(T\) is \(\sum_p|\sum_{t:p_t=p}(y_t-p)|\). A fractional policy instead places a deterministic finite law \(z_t\) at each bit prefix and incurs \(\sum_p|\sum_t z_t(p)(y_t-p)|\). Write \(F_T\) for its infimum worst-string loss, \(B_T\) for the supremum over presampled string laws of the best expected point loss knowing the law but not the draw, \(O_T\) for the infimum randomized point worst-fixed-string expected loss and \(V_T\) for its adaptive analogue, the opponent allowed to use earlier realized prices and bits.

A word is a finite probability tree of arrivals on \([n]\), with possibly auxiliary entry signals refining earlier entries, including the current letter but not automatically revealing the continuation tape. Repetitions, empty words and early termination are legal. Given an entry \(i\), \(p_i^\pm\) are the probabilities that every subsequent letter lies strictly above/below its letter; an empty future succeeds both ways. Put
\[
 a=1+s/2,\qquad D_s(n)=\sup_{\text{finite trees}}\mathbb E\sum_i(p_i^+p_i^-)^a,\qquad
 s_*=\min\{s\in[0,1]:D_s(n)\le n^s\ \forall n\ge2\},\quad g_*=(1+s_*)/(2+s_*).
\]
Below \(s=s_*,\,g=g_*,\,a=1+s/2\) unless varying the argument of \(D\). Constants may depend on this fixed \(s\), not on horizons, alphabets or chosen groups. The following assertions concern *cumulative scalar* error:
\[
 cT^gL(T)^{-3(1-g)}\ \le F_T\le B_T=O_T\le V_T\le CT^gL(T)^{2-g},
 \qquad 1\le V_T/F_T\le C' L(T)^{5-4g}.
\]
In particular, with the separately certified strict binary exponent bound \(g>24216785303321/41731742120121\), the exponent is **strictly below** \(111791569387321/41731742120121\), hence below \(2.678814\). The symbolic theorem below does not require that numerical certificate and proves all five transfer lemmas. Attribution: the critical word machinery, the horizon filler and the bounded-prefix transfer originate respectively in the supplied frozen binary-calibration manuscript, C2 report and prior G4 proof; this note joins and rederives the arguments.

**Game order.** Freeze a point tape to a finite pure forecast tree. Round each distinct price just once across that tree, to its two neighboring fractions of denominator at most \(T\), preserving its mean; simulate the original internal decisions. For any fixed string the cost of a pre-merge bucket, \(|k-jp|\) with \(j\le T\), is affine between these fractions. Merging balances cannot increase the norm. Thus the finite dictionary suffices in both fixed-string formulations; finite matrix minimax gives \(B=O\). Taking the point marginals at each bit prefix in a finite mixed policy gives a feasible fractional law; Jensen on the whole ledger for each string gives \(F\le O\). Finally \(O\le V\) by inclusion; do not use rounding against adaptive opponents.

**Criticality.** Independent substitution of a fresh inner word at each outer arrival in lexicographic order gives \(D_s(nm)\ge D_s(n)D_s(m)\): success at each of two levels suffices, hidden outer continuation stays independent of the fresh copy, and expected weighted counts multiply. The outer generator advances even on empty copies. Padding and powers of any fixed alphabet show \(\lim_{n\to\infty}\log_nD_s(n)=\sup_{m\ge2}\log_mD_s(m)=d(s)\): sandwich \(n\) above \(m^{\lfloor\log_m n\rfloor}\). Pathwise there are at most \(n\) strict records of each sign, so \(\mathbb E\sum_i p_i^\pm\le n\) and Cauchy gives \(\mathbb E\sum_i\sqrt{p_i^+p_i^-}\le n\). Hölder interpolation of this half-power with \(1+t/2\), for \(0\le s<t\le1\), gives \(D_t(n)\le D_s(n)\le n^{(t-s)/(1+t)}D_t(n)^{(1+s)/(1+t)}\). This also bounds pressure by \(n\) (and \(D_s(1)=1\)). Hence \(d\) is continuous, nonincreasing, and \(d(1)\le1\). Emit 2, then equiprobably 1 or 3: \(D_0(3)\ge5/4\). There is a unique crossing \(d(s)=s>0\), exactly the minimum above. In particular \(D_s(n)\le n^s\) at criticality and \(2^{-sr}D_s(2^r)=2^{o(r)}\). No rate of convergence is used.

## 1. Pressure at a useful scale (input 1)

Use a large *nominal* horizon \(N\), \(J=L(N)\), \(U=\sqrt N/1024>1\). Let \(e_r=2^{-sr}D_s(2^r)\le1\). Some \(r\ge J\) satisfies \(e_{r-j}\le2e_r\) for every \(0\le j\le J\): otherwise start at \(kJ\) and descend by at most \(J\) indices while doubling, at least \(k\) times. For this fixed \(J\), \(2^k e_{kJ}>1\) eventually. Take \(M=2^r\) and a finite word of pressure at least \(D_s(M)/2\). For all relevant \(j\),
\[
 D_s(M/2^j)\le 2\cdot2^{-sj}D_s(M).
\]

Use binary leading digits of letters \(0,\ldots,M-1\). At an original entry of positive strict product let \(P_k^\pm\) be the conditional **weak** directional probabilities of its length-\(k\) prefix (equality allowed). In particular both are positive, and \(P_0^\pm=1\). Take \(j+1\) the first \(k\) such that \(2^{(2+s)k}/(P_k^+P_k^-)^a\ge U\); it exists by \(k=J\). Bin \(P_j^+,P_j^-\) into factor-two bins with dyadic lower endpoints \(A,B\) (use endpoint 1 for 1). Set
\[
 n=2^j,\quad P=AB=2^{-h},\quad R=n^s/P^a,\quad H=n^2R\le 4^aU\le 8U,\quad
 \alpha=(a-1)/a,\ \beta=a-1,\quad \omega=(H/U)^\alpha .
\]
The class is \((j,h)\); its type is \(u\) with \(A=2^{-u}\). There are \(O(J)\) types since \(2^{ah}\le8U\). A run is a contiguous stretch of the same prefix at the stated depth. Count one representative at the **first** class member in each such run; call the number \(N_{jh}\).

We bound pressure covered by a representative. First fix a block of \(m\) consecutive letters and a run in that block. At the first designated hit let \(E_\pm\) be the two weak block events, with probabilities \(P_\pm\) in bins of lower endpoints \(p,q>0\). All designated hits have the same bins. Tilt the conditional continuation by density \((1_{E_+}/P_++1_{E_-}/P_-)/2\), of mean one. At a later designated hit in this run the events are unchanged and the conditional mean density is between \(1/2\) and 2, because the two conditional probabilities are in the original bins. For sign \(d\), original global strict success implies both \(E_d\) and inner strict success on the subsequence of designated hits until exit. Its tilted conditional probability is at least the original global strict probability divided by \(4P_d\). Retain original entry histories as signals in the tilted inner word. Multiplying both bounds, using the lower bound on the reach-density, and the definition of \(D_s(m)\) shows that expected *original* strict pressure of these hits is at most \(C(pq)^aD_s(m)\), conditional on their first arrival.

Within a parent run first fix a type and condition at its first hit. For child-prefix probabilities use bins with lower endpoints \(Ax,By\), where \(x,y\le2\) are positive dyadics. The crossing test gives
\[
 xy\le X=(2^{2+s}H/U)^{1/a}.
\]
For fixed bins, take the first designated hit of each left-child run. Their negative weak child successes are disjoint: between two such runs a right-child visit destroys the earlier success. Each success implies the parent negative event already defined at the first type hit. By conditioning on the child entries their expected number is at most \(2B/(By)=2/y\). For right-child runs use the positive event and \(2/x\). Apply the tilt bound within each child with \(m=M/(2n)\), pad to \(M/n\), and sum. The dyadic sum is at most
\[
 \sum_{x,y\le 2,\ xy\le X}(xy)^a(1/x+1/y)\le C_a X^{a-1}:
\]
for \(x^ay^{a-1}\) sum \(y\le X/x\) first, then sum \(x\); reflect the other term. Thus the expected original pressure of this type is at most \(C\omega P^aD_s(M/n)\) at its first occurrence. If the representative has type \(u_0\), the chance of encountering \(u\) before leaving the run is at most \(\min(1,2^{1-|u-u_0|})\): the same fixed parent sign event must have posterior at least the new lower bin at its first hit, whereas its original posterior was at most twice its old endpoint. Use the negative sign for \(u>u_0\), positive for \(u<u_0\). Summing this geometric bound eliminates a type-count loss. Every positive-pressure entry belongs to one class. Summing and cancelling \(D_s(M)\) from the near-optimal total and scale bound yields
\[
 c\le\sum_{j,h}\omega\,\mathbb E N_{jh}/R. \tag{1}
\]

For a class take all its depth-\(j\) runs as a no-equal-neighbors word. Observe a represented run at the representative; otherwise observe it at exit (which can expose the first letter of the next run but goes no further). At a representative its weak probabilities equal \(P_j^\pm\). Let \(d\) be the rarer direction of the next run move (fixed ties; use an independent fair direction on termination), \(r_\pm\) the probabilities, and let \(b\) be the dyadic lower endpoint of \(\min r_\pm\). A weak success implies the corresponding departure or termination, so \(P_j^\pm\le2r_\pm\); both are positive. Let \(m_i\) be expected representatives in \(i=(j,h,b,d)\).

Here is the marking construction used twice below. At a selected hit with \(b_0=\min r_\pm>0\), mark with probability \(b_0/r_D\) for actual next direction \(D\), using an independent coin. At entry disclose **only** the mark in addition to old information. Earlier lookaheads end by the next run entry. Mark probability is \(2b_0\); conditional on it each next direction has probability \(1/2\), and the marked probability of weak success on side \(e\) is at least \(w_e/(4r_e)\), where \(w_e\) is the old weak probability: at least \(w_e/2\) of the old mass both succeeds and has direction \(e\), counting half of termination. Construct the word from this law; the forecaster need not make anticipatory decisions.

Mark only group \(i\). On each letter track the **signed run length of its consecutive marked departure signs**, regardless of skipped outputs; append its pre-update coordinate to the current letter in lexicographic order. Emit if that coordinate lies in \([-3,3]\). On a positive weak success, each marked departure from this letter before any later return is positive, so pre-update coordinates of successive such returns strictly increase (including the change from a negative coordinate); reflect for a negative success. This remains true across skipped marks. A skipped mark has four preceding consecutive equal departures at that letter. Map each skip injectively to the first of those four. At any marked start the probability that a specified run of four equal departures exists, including that start, is at most \(2\cdot2^{-4}\): condition successively at the next three reached marks, counting nonexistent returns as failure. Hence expected emitted count is at least \((7/8)2b\,m_i\). Reflect and rename the type coordinate if necessary so the rare direction is positive. Guards at every emission of type \(u\) are at least \(A/(8b)\) and \(B/4\), and by the bound \(P_j^\pm\le 2r_\pm\) above we have \(A\le P_j^+\le 2r_+<4b\) and \(B\le P_j^-\le 1\), whence \(P/b\le 4\) and
\[
 c b\,m_i (P/b)^a\le D_s(7n)\le (7n)^s,\qquad
 k_i:=m_i/(R b^\beta)\le C. \tag{2}
\]
Selecting, reflecting and skipping are built into a finite filtered comparison word, never a choice of realized future successes.

Let \(R'=Rb^a,\ H'=n^2R'\), \(w_i=\omega b^\beta\); (1) is \(c\le\sum w_i k_i\). For fixed \(j\), \(H\) grows by \(2^a\) when \(h\) increases by 1 up to \(8U\); \(b\) runs over negative powers of 2. Take fixed \(E\) with \(E\alpha>2\). By (2) the discarded groups \(H<UJ^{-E}\) or \(b<J^{-E}\) contribute at most \(C(J^{1-E\alpha}+J^{1-E\beta})=o(1)\), summing geometric tails at each of \(O(J)\) depths. On the good set,
\[
 \sum w_i k_i\ge c,\qquad UJ^{-E(1+a)}\le H'\le8U . \tag{3}
\]
Put \(v=1+\log_2(8U/H')=1+r+az\), \(r=\log_2(8U/H)\ge0,\ z=\log_2(1/b)\ge0\). For each depth \(r\) lies on a shifted lattice of spacing \(a\), \(z\) is integral, and \(w_i=8^\alpha2^{-\alpha r-\beta z}\). Geometric series with every fixed polynomial moment converge uniformly over the shift; there are only two directions. Thus \(\sum w_i v^K\le C_KJ\) for each fixed \(K\ge0\), and (3) gives some good group with \(k_i\ge c_K v^K/J\).

## 2. Matched strict words and an all-horizon filler (inputs 2 and 3)

For that group the strict word on \(7n\) letters just constructed has expected count \(\sum_u\mathbb E Z_u\ge c k_iR'\). At each type-\(u\) output run an independent reflected copy of the whole word, retaining only type \(u\). The selection uses entry information; the outer future remains hidden throughout the inner call. Independent inner and outer directional successes imply success of the lexicographic pair, also on empty intervening calls. Within a matched type the two opposite guard products are each at least \(\xi=P/(32b)\). The resulting word on \(m=(7n)^2\) symbols has at every entry both guards \(\ge\xi\), and its length \(Z\) satisfies
\[
 \mathbb E Z=\sum_u(\mathbb E Z_u)^2\ge c k_i^2(R')^2/J. \tag{4}
\]
This is an expected-count statement by conditioning at each outer entry, not a product of pathwise counts on a single tape.

Define \(A_0=(R')^2\). At every reached entry, conditioning on it leaves a legal continuation with the same future entry guards. Thus its future expected count is \(\le D_s(m)/\xi^{2a}\le C A_0\). Counting chronological pairs gives \(\mathbb E Z^2\le(1+2C A_0)\mathbb EZ\). Since \(R'\ge4^{-a}n^s\) and \(H'=n^2R'\), \(R'\ge 4^{-2a/(2+s)}(H')^{s/(2+s)}\); on the good set it grows faster than any power of \(J\). Set \(B_0=\lfloor A_0\rfloor\). Cauchy with \(\min(Z,B_0)\) and \(Z^2/\min(Z,B_0)\le Z+Z^2/B_0\) (zero at \(Z=0\)) gives \(\mathbb E\min(Z,B_0)\ge c\mathbb EZ\). Truncation preserves guards.

For a word on \(m\) letters of cap \(B\) and uniform two-direction guard \(\xi\), call \(m^2B\) its budget and \(m\xi\mathbb EZ\) its gain. Lexicographic independent substitution multiplies budgets and at least multiplies gains, by the same entry product argument; no calibration bound is used as a filler. Since \(2-1/a=2g,\ 2+s/a=4g\), we have
\[
 m^2 A_0=7^4(H')^2,\qquad m\xi A_0=(49/32)(H')^{2g}. \tag{5}
\]
In particular \(N_0=m^2B_0\asymp(H')^2\) is at most \(N\) since \(7^4(8/1024)^2<1\), and at least \(cN/J^{2E(1+a)}\). The capped word has gain \(\ge c N_0^g k_i^2/J\). First take \(K=0\): this gives at every large integer horizon \(t=N\) a word of budget \(\le t\), gain \(\ge c t^g/L(t)^C\) for a **fixed** \(C>3+2E(1+a)g\). One terminating letter covers bounded \(t\) by reducing \(c\). Now select at arbitrary \(N\) with \(K=C/2\). Gain is \(\ge cN_0^g v^C/J^3\). For \(t=\lfloor N/N_0\rfloor\), \(N_0t\ge N/2\) and \(L(t)\le C'v\), since \(N/N_0\le C''(U/H')^2\). Substitute the previously established coarse word at \(t\). Its cost multiplier fits, and its logarithm is paid by \(v^C\); the resulting strict word of budget \(\le N\) has gain \(\ge c N^g/L(N)^3\). This is the desired all-horizon filler, independent of the improved lower bound below.

## 3. From guarded letters to fractional error (input 4)

Put rank \(i\) at \(\nu_i=1/4+i/(2m)\), \(1\le i\le m\). For a word of cap \(B\) and \(T\ge m^2B\), presample its hidden generator and then generate \(m^2\) independent Bernoulli bits of the emitted mean at each visit. Fill the remaining rounds by repeating one independent fair bit (draw it even if the fill is empty). Thus the law of **the entire string** is independent of the forecast policy. A successful sign means that all later means are on that side at distance at least \(1/(2m)\).

Fix a fractional policy. Its possible prices across the finite prefix tree form a finite set. For a single price at a single block let \(B_-,B_+\) be pre/post balances and \(e=B_+-B_-\). If near (\(|p-\nu|\le1/(12m)\)), choose \(d=\operatorname{sign}(e)\), with positive ties. Otherwise choose \(d=\operatorname{sign}(\nu-p)\). Write \(u=(dB_+)_+-(dB_-)_+\), so \(2u=|B_+|-|B_-|+de\). Charge \(u\) only when sign \(d\) succeeds and the fill bit favors it (1 for +). Near charges use \(u\ge0\) pathwise; at far prices \(d\) is fixed at entry and \(\mathbb E[u\mid\text{entry,past}]\ge0\) by predictable nonnegative signed drift and convexity. Current noise is independent of generator continuation conditional on arrival and past; at near prices one can condition on the block noise to fix \(d,u\), at far prices factor the success probability *before* using the sign of the expectation. Thus expected charges dominate \(\xi/2\) times the expected sum of the \(u\)'s.

Conversely condition on the means and fill bit. For each price consider the maximal final suffix of blocks far from the price on the fill side. A charged far block is in that suffix; all uncharged increments of the fill-side positive part within the suffix have nonnegative expectation since their charge status is now fixed and signed drift is nonnegative. A charged near block forces every later block far on that side by the spacing, so there is at most one and it immediately precedes the suffix. Its charge is bounded by the fill-side positive part at suffix entry. This bound also holds if there is no near charge, as that positive part is nonnegative. Telescoping and using monotonicity during fill bounds all expected charges by the expected terminal norm.

At a reached block let \(f\) be the conditional expected fraction of mass assigned to far prices. Summed far \(de\) has conditional mean at least \(mf/12\). With \(v=m^2\nu(1-\nu)\ge3m^2/16\), the total centered noise \(S\) has fourth moment \(3v^2+v(1-6\nu(1-\nu))\le3v^2\). Hölder gives \(\mathbb E|S|\ge(\mathbb ES^2)^{3/2}/(\mathbb ES^4)^{1/2}\ge m/4\). Far centered noise has expected absolute size at most \(m\sqrt f/2\), by predictable orthogonality and the square of the far mass proportion being at most that proportion. Near drift loses at most \(m(1-f)/12\) in expectation; near \(\sum de\) dominates the absolute sum of its increments. When \(f\ge1/8\) use far drift alone (near \(de\ge0\)). Otherwise the combined bound is \(m(1/6-\sqrt f/2+f/6)\ge m/96\): the function decreases up to \(1/8\) and the endpoint satisfies the inequality. Summing the identities for \(2u\) over prices and blocks telescopes the absolute-value changes to the nonnegative pre-fill norm. Comparing upper and lower charges gives
\[
 F_T\ \ge\ \xi m\,\mathbb E Z/384.
\]
This is a worst-string lower bound because the policy was arbitrary and the prescribed string prior does not depend on it.

## 4. Reaching the true horizon without three whole log losses

A bounded finite word with \(\mathbb EZ\ge4k\), for integer \(k\ge1\), has a fixed reached output prefix after which the first \(k\) remaining letters have conditional expected count at least \(k/2\). Otherwise at every reached prefix of length divisible by \(k\) the probability to survive \(k\) more letters would be less than \(1/2\) (a prefix with probability at least half already suffices). Iterative conditioning gives \(\Pr(Z\ge jk)\le2^{-j}\) and then \(\mathbb EZ\le 2k\), impossible. Choose the prefix offline and condition on **reaching** it, not on future success. Uniform entry guards first average down to ordinary emitted prefixes; in the new word, conditioning at a reached nonempty suffix prefix equals conditioning on the concatenated prefix in the old word. Cutting its future short only increases the successes. No prediction rounds were played in the removed prefix.

For the actual \(T\) let \(I=L(T)\), \(N=TI^3,\ J=L(N)\); \(I\le J\le4I\). Use (3)–(4) with \(K=5\). Then \(\mathbb EZ\ge c_1 A_0 v^{10}/J^3\), and (5) gives \(m^2 A_0=7^4(16U)^2 2^{-2v}\). Choose fixed \(\eta>0\) such that \(4\eta\le c_1\) and \(\eta(7^4\cdot256/1024^2)\sup_{v\ge1} v^{10}2^{-2v}\le1\). Set \(k=\lfloor\eta A_0 v^{10}/J^3\rfloor\). The good-set estimate on \(R'\) justifies \(k\asymp \eta A_0 v^{10}/J^3\) uniformly for large \(T\). Reroot as above to get cap \(k\), expected length \(\ge k/2\), same \(m,\xi\). The integer budget \(T_0=m^2 k\) obeys
\[
 c T v^{10}2^{-2v}\le T_0\le T,
\]
using \(T/64\le N/J^3\le T\). Hence \(t=\lfloor T/T_0\rfloor\ge1,\ tT_0\ge T/2,\ L(t)\le C v\), with no factor of \(J\) inside the last logarithm. From (5),
\[
 m\xi k/2=c_*T_0^g(k/A_0)^{1-g}/2
 \ge cT_0^g\,v^{10(1-g)}/J^{3(1-g)},\quad c_*=49/(32\cdot7^{4g}).
\]
Substitute the established \(t^g/L(t)^3\) filler at every emission. Since \(10(1-g)\ge10/3>3\), the product budget fits \(T\) and product gain is \(\ge cT^g/I^{3(1-g)}\). Apply the separated-block lemma only now. Against a fair constant string the expected loss from the first fractional forecast is \(1/2\) and later increments have the same sign in each bucket; this absorbs the finitely many small horizons.

## 5. The adaptive point upper (input 5)

**Weak records from strict pressure.** In a no-equal-neighbors word of length at most \(T\) on \(n\) letters, mark every eligible hit by the balanced next-direction rule of §1. If \(\min r_d=0\) the weak product is zero. Else write \(b_0=\min r_d\). Without a cutoff the marked directional guards from weak successes have product at least \(w_+w_-/(16r_+r_-)\); multiplying its \(a\)-power by \(2b_0\) dominates \(16^{-a}(w_+w_-)^a\) because \(r_+r_-\le b_0\), \(a\ge1\). Use the signed run coordinate as before, **stopping** the whole word before a coordinate exceeds \(K=1+\lceil\log_2(4T^2)\rceil\) in absolute value. An overflow needs a chain of at least \(K\) identical same-letter marked signs. Conditional at its first mark, a specified chain has probability at most \(2^{-K}\) by the successive-entry argument. At most \(T\) starts, two signs and at most \(T\) lost scores cost \(2T^2 2^{-K}\le1\) in expectation. At retained entries on weak success every marked return precedes a strictly advanced coordinate, and stopping short only helps. Therefore
\[
 \mathbb E\sum (w_+w_-)^a\le C\{D_s(n(2K+1))+1\}
 \le C n^s L(T)^s. \tag{6}
\]
Unlike the homogeneous-group count in §1, an *unweighted* mean skipped count would not control heterogeneous pressure.

**A finite allocation game.** Put \(\Delta=2^{-\lceil(\log_2T)/2\rceil}\). A word of at most \(T\) requests names dyadic cells of width \(\Delta\) (include 1 in the last cell). At each prefix assign a total unit of mass to options \((h,j,d)\), \(h=1,1/2,\ldots,\Delta\), \(j\) the containing cell index, \(d=\pm\). A plus placement survives if every later request index at width \(h\) is \(\ge j-3\); minus uses \(\le j+3\). The charge is \(h\) times directionally surviving mass plus, for each signed label, \(\gamma/h\) times the maximum mass deposited when *either* sign survives (zero if none). Encode this maximum by a hidden coupon on at most one eligible visit per signed label. Decorated words form a finite set. For a prior on them, the cheapest conditional action at a request has unit cost
\[
 r=\min_{h,d}\big\{h\,\Pr(S_{h,d}\mid H)+(\gamma/h)\Pr(Q_{h,d}\mid H)\big\}.
\]
Here \(H\) is the observable request prefix, not the coupons. Costs against fixed decorated words are linear in all prefix allocations. Finite minimax (pure prefix tables span these allocations via marginals) turns a uniform bound on expected \(\sum r\) against every such prior into a deterministic fractional prefix table with that worst charge against every word.

Let \(R=\min(1,r)\). At the root width \(1\) survival is certain and its two coupons bound expected total excess above 1 by \(2\gamma\). Hits with \(R<4\Delta\) contribute at most \(4T\Delta\). At every other hit, the coarsest width qualifies and the finest cannot qualify for the threshold that *both* survival probabilities be \(\ge R/(2h)\). Take the finest qualifying width \(h\). Choose a failing sign at \(h/2\) by a deterministic prefix rule; its conditional coupon probability must be at least \(Rh/(4\gamma)\), since its survival charge is \(<R/2\) and its total cost \(\ge R\).

Fix a width and index residue modulo eight. Retain qualifying selected hits here, and compress consecutive visits to the same index into one run. Let \(E_d\) denote its weak directional success in this run word. At each hit \(i\) of that run \(P_{i,d}=\Pr(E_d\mid H_i)\ge R_i/(2h)\), since a buffered survival implies weak survival on the selected residue (distinct indices differ by at least eight). A selected finer coupon implies one \(E_d\): even on the two finer half-cells a wrong move to another same-residue index violates the buffer. There are at most four such coupons during a run (two half-cells, two labels). Multiply the finer conditional coupon bound by \(4\gamma R_i^{1+s}/h\), sum at reached hits and use \(R_i\le2h\min_d P_{i,d}\). Conditional on entry, with \(M_d=\max_{i\ \mathrm{in\ run}}P_{i,d}\),
\[
 \mathbb E\sum_{i\ \mathrm{in\ run}}R_i^{2+s}
 \le C\gamma h^s\,\mathbb E[(1_{E_+}+1_{E_-})\min(M_+,M_-)^{1+s}]. \tag{7}
\]

**Use exit information without revealing the direction.** At exit (first differing selected hit, or news that the word ended), the maxima are known; set \(U_d=\Pr(E_d\mid\text{exit})\). All expectations in this paragraph condition on the original run entry. Write \(f_d\) for the decreasing rearrangement of \(U_d\), \(\mathcal H f(x)=x^{-1}\int_0^x f\). First crossing proves \(M_d^*(x)\le\mathcal H f_d(x)\): at the first hit with posterior at least \(z\), the crossing event of mass \(y\) has \(zy\le\mathbb E[U_d1_{\rm cross}]\le\int_0^y f_d\); for \(x\le y\) the average at \(x\) is no smaller. Replace \(1_{E_d}\) by \(U_d\) in (7). The expectation of a product of nonnegative variables is at most the integral of the product of their decreasing rearrangements, by integrating level-set intersection probabilities. The rearrangement of a minimum is bounded by the minimum of the rearrangements. Hence the rightmost expectation is at most
\[
 \int_0^1 (f_++f_-)\min(\mathcal H f_+,\mathcal H f_-)^{1+s}
 \le 2\int_0^1(\mathcal H f_+\mathcal H f_-)^a
 \le 2(a/(a-1))^a\int_0^1(f_+f_-)^a.
\]
For the first bound \(f_d\le\mathcal H f_d\) and \(u v^{1+s}\le(uv)^a\) for \(u\ge v\). Averages of two decreasing functions have product at most the average of their product by integrating paired differences. Finally \(\|\mathcal H f\|_a\le a\|f\|_a/(a-1)\): integrate \((\int_0^x f)^a x^{-a}\) by parts, dropping the nonpositive upper endpoint and using Hölder; the lower boundary is zero for bounded \(f\).

To pay this integral using (6), enrich the run-word entry by a signal. Independently choose a hidden fair direction, sort the conditional exit atoms decreasingly by \(U_d\) for that direction, tie-breaking by fixed order; spread each atom uniformly on its cumulative-probability interval, and disclose only the cell containing this rank in the **common refinement** of both orders' interval partitions. There are finitely many signal cells. For either direction the rank is uniform at entry, so after the signal the hidden direction is still fair. On a cell \(C\) the weak probability for side \(d\) is at least \(f_d(C)/2\), from the branch with hidden direction \(d\): the signal in that branch depends only on the exit atom and independent coins. Earlier ranks concern exits no later than the current original entry, hence introduce no extra information about its continuation given the full current prefix. Averaging the products over cells thus pays \(4^{-a}\int(f_+f_-)^a\) in weak pressure at this entry. The comparison word is on at most \(1/h\) letters, length \(\le T\), with no equal consecutive symbols. Equation (6) bounds the sum of these integrals in expectation by \(C h^{-s}L^s\) per residue and width. Multiplying by \(h^s\) in (7), summing eight residues and \(O(L)\) widths yields \(\mathbb E\sum_{\rm retained}R_i^{2+s}\le C\gamma L^{1+s}\). Hölder over time, then Jensen, gives
\[
 J_\gamma\le 4T\Delta+2\gamma+
 C T^{\,1-1/(2+s)}(\gamma L^{1+s})^{1/(2+s)}. \tag{8}
\]
Here \(J_\gamma\) is worst fractional charge, not a calibration loss.

**Round allocations.** Write \(D=2\) times the number of levels, \(M<4/\Delta\) the total number of signed labels. Use \(\Gamma=8 L\) for \(T\ge2\), \(\gamma=2D\Gamma\). At every request remove fractional options below \(1/(2D)\); at least half the mass remains. In the normalized lottery each label has probability at most \(2\lambda\), with \(\lambda\) its original allocation (zero for unavailable labels). For every label update its debt \(d\leftarrow\max(0,d+1_{\rm chosen}-4\lambda)\) from 0. The expected multiplier before reflection in \(e^d\) is at most \(e^{-4\lambda}(1+2\lambda(e-1))\le1\); reflection adds at most one per label. A supported choice minimizing the total updated exponentials keeps their sum \(\le M(T+1)\) pathwise. Every label count on *any* request interval is thus at most four times its fractional mass there plus \(\log(M(T+1))\), by the debt recursion. For one fixed signed label directional survival is a suffix of the hits to its cell: start just after the last offending request for its sign. The extra \(h\log(M(T+1))\) per label sums to \(O(L^2)\), since there are \(2/h\) labels at that width. A nonzero pure opening occurred with \(\lambda\ge1/(2D)\) on a visit surviving at least one side, so \(\Gamma/h\) is already covered by \(\gamma\lambda/h\). The resulting deterministic table has pure charge \(J_\Gamma^{\rm pure}\le4J_\gamma+O(L^2)\).

**Return to clipped point prices.** For each interval \([x,x+h)\) use two separately accounted labels, with prices \(p_+=\max(0,x-h)\), \(p_-=\min(1,x+2h)\). Merging equal prices only helps terminal cost. Against any prior on pure adaptive opponents on this fixed finite grid, the conditional mean \(e\) of the current bit is known at each reached history; a predictable point choice cannot affect that current conditional law. If some label with balance \(B\) has \(\sigma B>1\) and \(\sigma(e-p)\le-h\) for one sign \(\sigma\), reuse that label (fixed priority, no request). Otherwise issue the finest-cell request of \(e\) and follow the pure table.

Fix a label of width \(h\) and a terminal test sign \(\sigma\). Let \(X\) be its signed increment, zero when unused, **masked to zero on reuses for the opposite sign**. Set \(c=3h\) on new placements at the label matching its designated sign to \(\sigma\), zero otherwise. Conditional on the past, \(\mathbb E\exp(h(X-c))\le1\). Indeed a bounded centered increment in a length-one interval has exponential moment \(\le e^{h^2/8}\) (the tilt-log moment has second derivative a variance \(\le1/4\)). A matching placement has expected signed increment \(\le2h\); an opposite placement has expected signed increment \(\le-h\) unless clipping makes the signed increment pathwise nonpositive. A matching reuse has drift \(\le-h\), and all other cases are zero. Consequently with probability at least \(1-1/T\), simultaneously on all deterministic intervals, signs and labels, \(\sum X\le\sum c+\log(4MT^3)/h\), by exponential Markov and a union bound over at most \(2MT^2\) tests. For \(T\ge2\), \(\log(4MT^3)\le8L\).

If the final \(\sigma B>1\), take the last crossing into the terminal stretch above one. Its crossing is a placement: a correctly signed reuse requires a preexisting excess, and a reuse from opposite excess cannot cross in one step. No masked reuse occurs during the stretch. For every placement there (including the crossing), all later requests survive for \(\sigma\): one past the forbidden edge of the three-index buffer would have mean at least \(h\) on the adverse-drift side of this price and would therefore have triggered a reuse, not a request. More explicitly, a later index \(\le j-4\) implies \(e\le x-3h\) for \(\sigma=+\), and an index \(\ge j+4\) implies \(e\ge x+4h\) for \(\sigma=-\); clipping cannot prevent the required drift. Matching placements are therefore chargeable at \(3h\) to surviving mass, and the crossing pays at most one \(\Gamma/h\) opening on a visit surviving some sign. Add the initial threshold \(1\) per label. On the bad event total cost is \(\le T\). Thus expected cost is \(O(1+M+J_\Gamma^{\rm pure})\). Finally finite matrix minimax on full policies removes the opponent prior; any unrestricted adaptive opponent restricted to these finite forecast histories has a mixture of pure bit policies. The forecaster may use private randomization in this last step. In (8), \(D=O(L),\gamma=O(L^2)\), \(M,T\Delta=O(\sqrt T)\), \(1-1/(2+s)=g\), and \((3+s)/(2+s)=2-g\). This proves \(V_T\le C T^g L^{2-g}\) at every horizon. Dividing by §4 gives the claimed exponent \((2-g)+3(1-g)=5-4g\).

## 6. Numerical corollary and what remains open

The separately supplied five-coordinate lower theorem states \(g>q_0=24216785303321/41731742120121\). The exact calculation is \(5-4q_0=111791569387321/41731742120121<2678814/10^6\). This numerical corollary uses the preexisting exponent certificate; it is not a new calculation of the Gaussian witness. The proofs of the five transfer inputs and the symbolic \(5-4g\) comparison above do not need that certificate. Strictly speaking one compares the **exponents**, not two big-O classes by the symbol “<”; the bound also implies \(V_T/F_T=o(L^{2.678814})\).

No \(4-3g\) or 2 upper exponent follows from the displayed estimates alone. Distributing normalized weight among \(\Theta(J)\) comparable depths with \(k_i\asymp1/J\) saturates the abstract selection loss, and equal expected type counts saturate (4). The first loss is squared in the independent copy, the second is another factor \(J\); rerooting converts these three powers to \(3(1-g)\), not \(2(1-g)\). These are equality patterns for the inequalities, **not** constructed extremal word laws or lower bounds on the ratio. On the upper side, reuse of the coarsest coupon estimate or a second, unearned cancellation of one of the \(O(L)\) factors in (8) would not be justified either. A possible further improvement requires new information on the joint depth/type distribution or a cheaper implementation of pure openings.

### Finite independent comparison

Appendix E, printed p. 89 of [Zou, arXiv:2612.26869v1](https://arxiv.org/abs/2612.26869v1), states the following for the **point games**; the first interval brackets the listed exact \(O=B\) before decimal rounding, and the second is the outward interval for \(V\).

| \(T\) | exact \(O=B\), numerator / denominator | \(O\) outward | \(V\) outward |
|---|---|---|---|
| 7 | 62325344088585936279956156303834328099331 / 37377359114203002417511304116188175479058 | [1.6674624,1.6674625] | [1.6803848,1.8325857] |
| 8 | 371665466132667813430371414730077144484440591153393285396661927843599186160644074227 / 204949617685330841867026453256252726462949606474710325869770556982783321032839073920 | [1.8134479,1.8134480] | [1.8270874,2.0027239] |

Independently constructed feasible fractional policies are in `finite_policies.json`. In breadth-first order, node 0 is the root; bit \(y\) gives child \(2i+1+y\). A row holds masses \(w_{ij}/10^9\) at \(j/8,\ j=0,\ldots,8\). Evaluating every string gives
\[
 F_7\le12902585923/8000000000,\qquad F_8\le1405834217/800000000.
\]
These are slightly below the earlier nine-price uppers \(3225647/2000000\) and \(28116687/16000000\), and confirm \(F<B=O<V\) at both horizons using the published point certificates. Our verifier checks nonnegativity, normalization, all 128/256 signed-ledger terminal losses, the rational comparisons and the stated digit transcription. No point-game optimality or asymptotic lemma is established by this enumeration; an independent feasible policy substitutes for replay of an unavailable original nine-price table.
