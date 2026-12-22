# A sharper gap-moment certificate for three-label exact-bucket calibration

## 1. Claim, status and assumptions

Fix integers $K\ge 3$ and $T\ge 1$. The horizon is known. At round $t$ the
forecaster chooses one $q_t\in\Delta_{K-1}$, where
$\Delta_{K-1}=\{q\in[0,1]^K:\sum_i q_i=1\}$. The opponent chooses
$Y_t\in\{e_1,\ldots,e_K\}$ simultaneously. Both may use the public past
and independent private randomness. The opponent may know the algorithm
but cannot see the current private forecast before acting. With equality
of vectors interpreted exactly, the score and value are
$$
 C_T=\sum_q\left\|\sum_{t:q_t=q}(Y_t-q)\right\|_1,\qquad
 V_K(T)=\inf_{\mathcal F}\sup_{\mathcal A}\mathbb E C_T.
$$
Only the distinct prices used on the realized path contribute. We give
bounds on the lower power $\liminf_{T\to\infty}\log V_K(T)/\log T$.
They apply to $g_*(K)$ when defined as a growth exponent, without an
assumption that this limit exists.

**Theorem.** In the three-label game the lower power is at least
$128112573425731/197649106348099$; this improves $842870/1300547$ but does not reach $649/1000$. From four labels on it is at least $2/3$. For $K\ge87$
Section 9 gives a larger rational power tending to one. For each fixed
power strictly below the stated attainable limit we give a constant
$c>0$ and, for every $T$, one oblivious law forcing expected score
at least $cT^g$ for all predictable forecasters. The law can be announced
in advance. It even works if the current mean and its generating prefix
are disclosed before the forecast.

**Status.** PROVABLE AS STATED. The sharper rational comparison is given
in Section 7. All constants may depend on the fixed power and dimension.
The proof also allows a predictable finite-support unit mass $f_t(q)$
in place of the indicator of $q_t=q$ in the score. Specializing to a
unit atom gives exactly the simultaneous game above.

The law first samples a finite schedule independently of the forecaster's
tape, then conditionally independent categorical outcomes with means
$p_t$. The complete schedule includes the generator trace, its auxiliary
entry signals, visited nodes, word randomness, offsets and padding sign.
It excludes the outcome draws. A disclosed prefix contains only the
signals explicitly available at that entry. In particular unused
continuation choices, auxiliary thinning marks for proof tests and the
padding sign stay hidden while active blocks run. Neither the schedule nor the outcome string needs feedback.
Thus $\mathbb E[Y_t\mid\mathcal F_{t-1}]=p_t$ for the information
just before the outcome that includes the current mean, past outcomes,
the generating prefix and the independent forecaster tape. The proof
also conditions on the complete schedule when computing noise. In a
filtration containing only public past outcomes, the conditional mean
is the posterior average of $p_t$. Revealing the schedule's **future**
to the player is excluded throughout.

**Strategy and dependencies.** A horizontal word may return to a rank.
For example, pair the horizontal word $(1,1,2)$ with vertical ranks
$(2,3,2)$. The second visit to the first horizontal rank gives a
new point. A price with vertical component between ranks two and
three sees opposite vertical drifts at the last two visits. Matching
their common vertical price still leaves a horizontal discrepancy. Section 2 pays for such
a move at the first level where the horizontal ranks differ. Section 3
turns the estimate into a power. Section 4 controls the multiplicities
of horizontal words. Sections 5 and 6 produce many guarded horizontal
returns by a discrete change of measure and a peak walk. Section 7
fits the vertical alphabet to those returns. Section 8 gives a shorter
construction with a spare fixed-probability coordinate. Section 9
uses skips and a capped tree for many labels. Section 10 isolates the
benefit of keeping returns in the word formula. No Brownian limit, numerical
eigenvalue, outside knot table or binary calibration exponent enters the
proof.

All random choices over a fixed finite horizon can be made on finite
trees after fixing a tape. A price appearing at some history remains
a separate label at all times, with weight zero when unused. There are
finitely many such labels on the tree. We sum over these labels before
averaging the tape. We use elementary algebra, finite conditional
expectation, Cauchy–Schwarz, logarithms and their elementary calculus.
All probabilistic estimates needed for growing trees are proved below.

## 2. A recursive schedule and its terminal balances

### 2.1. Letters, returns and geometry

A finite word law on $n$ ranks emits one rank at each reached entry,
with a specified history at entry. A **guard** of size $\rho$ means
that, given every positive-probability entry history, for each of the
two signs the chance that *every* later rank is strictly on that side
of the current rank is at least $\rho$. Both events include an empty
suffix. Extra entry signals are allowed. An unqueried future coin remains
hidden. Deleting entries by decisions known at arrival preserves a
guard for surviving entries since each suffix can only shorten.

Use the following two words.

* The horizontal word has length at most $H$, mean length $\mu>1$,
  at most $m$ occurrences of each of $n$ ranks on every realization,
  and guard $\rho>0$.
* The vertical word has at least $m$ distinct entries with no repetition
  on $P$ ranks and guard $\tau>0$. We only need its first $m$ entries.

At a node draw a fresh horizontal word. For each horizontal rank take
its own independent vertical word. The $j$-th arrival of that rank uses
the $j$-th vertical letter of its word. Thus children have distinct
ordered pairs of ranks. Visit children in order, finishing each child's
entire independent subtree before continuing the parent. Use $D\ge1$
levels, giving an expected $M=\mu^D$ leaves and at most $H^D$ leaves,
by induction conditioning on each node's length. Empty subtrees cause
no difficulty. No future continuation of an unfinished ancestor is
exposed while its child runs.

Put
$$
 \delta=\min\{\rho/(2n),\tau/(2P)\},\qquad
 X=\delta/\rho,\quad Y_v=\delta/\tau,\quad
 h_j=X^j/8,\qquad l_j=\delta Y_v^j/8.
$$
Use root intervals starting at $1/8$ horizontally and $1/4$ vertically,
of lengths $h_0,l_0$. Within an interval starting at $a$, child rank
$i$ starts at $a+2(i-1)h_j$ and has length $h_j$ at horizontal level $j$.
Use $l_j$ in the vertical version. These closed intervals fit by the
choice of $\delta$, with gaps at least one child length. Each leaf
uses the two midpoints as its first and second means, denoted $x,y$.
For $K=3$ the third mean fills the simplex. For $K\ge4$ fix class
three at $1/4$, put the remainder on class four and use zero elsewhere.
The largest possible sum of the two coordinates is at most $1/4+3/8$,
leaving enough slack. Each leaf has $L\ge1$ rounds.

Use one independent fair sign $d_{\ast}$ for padding to the horizon,
taking both upper root endpoints for plus, both lower endpoints for
minus. Complete this vector in the same way. Sample the sign even
when there is no padding. At a physical visit, horizontal tests
on all ancestors give conditional success at least $\rho^j$ through
level $j$. Indeed each test concerns only the unexposed continuation
of that ancestor's horizontal word, whose conditional law uses its
own reached prefix. Earlier sibling subtrees and the vertical words
use independent randomness. At first divergence the later horizontal
interval then lies strictly on the specified side.

For a vertical test on a visited child use the whole remaining word
of its own horizontal rank, including unused letters. Independently
thin its strict-side event to conditional probability exactly $\tau$
for each sign. Given a prefix with event probability $p\ge\tau$,
intersect it with a fresh Bernoulli mark of probability $\tau/p$.
Use one mark per child and sign, shared by all descendant leaves.
Keep the marks hidden. The success of all tests down a visited path
has conditional probability $\tau^D$ for either fixed sign. The joint
test on the first $j-1$ ancestors has probability $\tau^{j-1}$ even
given the generating prefix through any leaf below them. To verify
this, fix such a prefix. On each unfinished ancestor the only
information about the tested vertical word is its prefix through
the *same* current child. Completed siblings use fresh randomness,
and nothing inside the current child queries the rest of that word.
The unused vertical continuations and marks are therefore conditionally
independent. This shared-prefix property will prevent repeated charges.

### 2.2. Horizontal charges at every scale

Write $C=\mathbb E C_T$ after fixing the tape. For each schedule,
the mean balance at price $q$ has increments
$w_t(q)(p_t-q)$ with $w_t(q)=\mathbb E[f_t(q)\mid\text{schedule}]$.
This follows by conditioning first on the past and predictability.
The sum of norms of the terminal mean balances has expectation at
most $C$ by the triangle inequality for expectations. Weights through
a block use only the generating history through that block, since
earlier categorical observations have the same law under every
completion. This uses the full trace in Section 1. Conditioning only on the
means could leave uncertainty about earlier disclosed signals.

In one coordinate write $B,B'$ for balances before and after an active
block, and $e=B'-B$. For $d=\operatorname{sign}(e)$, using plus at zero,
the increase of the corresponding positive part is
$$
 U=(dB')_+-(dB)_+\ge0,\qquad
 2U=|B'|-|B|+|e|.
$$
At level $j$ make each full child subtree a block. Apply this identity
horizontally. When $e\ne0$, some used mean lies on the chosen side of
$q_x$ inside the child's interval. Select the increase when all $j$
horizontal tests hold for $d$ and $d_{\ast}=d$. Its conditional selection
probability after this subtree is at least $\rho^j/2$. The sign and
amount are fixed by then, and the ancestor tests are still unqueried.
After the first selected positive increase at this price all later
active horizontal means lie on the chosen side of the price. Padding
does too. All selected signs agree. Inserting the missing increases
of this same positive part after the first selection can only increase
the sum, which telescopes to at most the terminal magnitude. Zero
increases can be ignored. Summing the identity over blocks and prices
telescopes the absolute changes to a nonnegative remainder, so
$$
 C\ge\frac{\rho^j}{4}\,\mathbb E\sum_{q,\,\text{level }j\text{ blocks}}|e|.
 \tag{1}
$$

Let $m_j$ be the expected active mass with horizontal price at distance
at least $h_j/3$ from the level-$j$ interval of the active leaf. Such a
price is on one side of the entire block, so its increments there have
one sign and $|e|$ covers at least $h_j/3$ times its mass. It follows that
$$
 m_j\le 96 C\delta^{-j}.                                            \tag{2}
$$
This bound uses the absolute value *after* summing a subtree. Closer
prices were included in the telescoping identity with their actual
aggregate sign.

### 2.3. Vertical cancellation across horizontal ranks

Let $D_y=\mathbb E\sum_{t\ \mathrm{active},q} w_t(q)|p_{t,y}-q_y|$.
Form vertical increases $U$ at leaves, with sign of $y-q_y$, choosing
plus at equality. The identity still holds if the assigned mass is
zero. Exclude a leaf-price pair only in the following case. There is
a first level $i$ of horizontal mismatch as in (2), and $q_y$ belongs
to the vertical parent interval at level $i-1$. The excluded increase
is at most its absolute drift, which is at most $l_{i-1}$ times mass.
Thus total expected excluded increases are at most
$B_0=\sum_{j=1}^D l_{j-1}m_j$. Select each remaining increase when
its whole vertical test succeeds and the padding sign agrees.
Since the increase, sign and exclusion decision use only the prefix,
the expected selected sum is at least
$$
                \frac{\tau^D}{2}(D_y/2-B_0).                       \tag{3}
$$

Fix a schedule, the marks and one price. Start from its first selected
positive increase at a leaf $a$. If none exists the selected amount
is zero. A later decrease of the padding-side positive part can occur
only at an opposing leaf $b$ with $q_y$ between the two means. Let $j$
be the first level where the two paths diverge. There are two cases.

* With the same horizontal rank at divergence, $b$ uses a later
  occurrence in that rank's vertical word. Success at $a$ puts its
  entire vertical interval on the chosen side, excluding opposition.
* With different horizontal ranks, $q_x$ must have matched $a$
  through level $j$. Otherwise the first mismatch $i\le j$ would
  have excluded $a$, since $q_y$ lies between two points of the
  common vertical interval at level $i-1$. The horizontal gap at
  divergence now forces $q_x$ to mismatch $b$ at level $j$. The
  decrease is at most $l_{j-1}$ times the mass at $b$.

At $b$, the success of the first $j-1$ vertical tests along its
own path is necessary in the second case. These are the very same
tests as at $a$. For an upper bound drop the requirement that any
specific $a$ was selected. For each $b,q,j$ charge at most once
using the indicator of these shared tests for the padding sign.
Conditional on the prefix at $b$ and the independent sign this
indicator has mean $\tau^{j-1}$. The mass and mismatch at $b$ are
already determined. This argument avoids conditioning on the future
event that a particular $a$ was the first selected leaf.

Padding after selection cannot decrease the positive part, since
the common sign points from the price towards the mean at $a$.
Telescoping from the first selection therefore bounds the expected
selected sum by $C+B_1$, where
$$
 B_1=\sum_{j=1}^D \tau^{j-1}l_{j-1}m_j\le12D C,
 \qquad \tau^D B_0\le B_1.                                        \tag{4}
$$
Here $\tau^{j-1}l_{j-1}=\delta^j/8$ cancels the scale in (2).
Combining (3) and (4) yields
$$
                     D_y\le(4+72D)C/\tau^D.                         \tag{5}
$$
This pays for a vertical correction even when the later horizontal
rank has a completely different vertical word.

## 3. Exact-price noise and the finite-word exponent

### 3.1. Disjoint sets and missing mass

The set for a leaf consists of prices within distance strictly less
than $h_D/3$ from its horizontal interval and strictly less than
$l_D/3$ from its vertical interval. These sets are disjoint on each
schedule. At first divergence either the horizontal intervals are
separated by at least $h_D$, or the vertical ones by at least $l_D$.
The total expected active mass missing its set is therefore bounded by
$$
 m_D+3D_y/l_D\le (192+1728D) C\delta^{-D-1}.                       \tag{6}
$$
We use (2), (5), $\tau^D l_D=\delta^{D+1}/8$ and $\delta\le1$.
If the missing mass exceeds $ML/16$, (6) gives the required estimate for missed
mass. We now treat the complementary case.

### 3.2. A noise estimate that allows fractional forecasts

Test class two when $K=3$, and the fixed class three otherwise.
Call the class $c$, and put $\nu=\tau$ in the first case and $\nu=1$
in the second. For a fixed schedule the total centered sum $Z$ in a
leaf block has $L$ independent centered Bernoulli terms of parameter
$p\in[1/4,3/8]$. Put $v=Lp(1-p)\ge3L/16$. The fourth moment of one
term is $p(1-p)(1-3p(1-p))$ by expanding the two values. Only fourth
powers and pair products of squares survive averaging the fourth
power of the sum. Thus
$$
 \mathbb E Z^4=3v^2+v(1-6p(1-p))\le3v^2.
$$
Two applications of Cauchy–Schwarz give
$(\mathbb E Z^2)^2\le\mathbb E|Z|\,\mathbb E|Z|^3$ and
$(\mathbb E|Z|^3)^2\le\mathbb E Z^2\,\mathbb E Z^4$.
Consequently $\mathbb E|Z|\ge\sqrt{v/3}\ge\sqrt L/4$.

For a visited leaf $i$, let $a_{it}$ be the actual forecast mass on
its set at time $t$ throughout the horizon, and put
$$
 S_i(u)=\sum_{t\le u}a_{it}(Y_{t,c}-p_{t,c}).
$$
Once the schedule is fixed, these sets are fixed and the weights are
predictable. The conditional mean of each next term is zero. On its
designated block the difference between the full centered sum and
the increment $Z_i$ of $S_i$ uses weights $1-a_{it}$. Its conditional
second moment is at most a quarter of the expected missing mass on that
block, because a later term has zero mean given earlier terms and
$(1-a_{it})^2\le1-a_{it}$. Cauchy–Schwarz over all visited blocks
with the schedule probabilities as weights gives
$$
 \mathbb E\sum_i |Z_i|\ge M\sqrt L/4
   -\tfrac12\sqrt{M\cdot ML/16}= M\sqrt L/8.
$$
For each fixed schedule the two endpoints of the designated block
are deterministic. At either endpoint $S_i$ is the conditional
expectation of $S_i(T)$ by summing the zero conditional mean
increments. Taking absolute values at both endpoints and adding
bounds the left side by $2\mathbb E\sum_i |S_i(T)|$.

On the disjoint sets, the sum of terminal magnitudes is at most the
actual score plus the full absolute drift in class $c$, by adding and
subtracting each exact forecast and using the triangle inequality.
For the fixed class, the expected full drift is at most $C$ since at
each price all mean increments have the same sign. For class two
in the ternary case the padding mean is constant. Its total absolute
drift at each price equals the magnitude of the padding mean balance,
bounded by the terminal mean magnitude plus the active absolute drift.
Thus the expected full absolute drift is at most $C+2D_y$. In both
cases we have
$$
          M\sqrt L/8\le (20+288D)C/\nu^D .                         \tag{7}
$$
Grouping prices was used only to upper bound absolute noise by the
actual exact-price cost. No forecast is moved or identified with
a neighboring vector.

### 3.3. Horizon choice

Take $L=\lceil(\nu/\delta)^{2D}\rceil$. Either (6) in the high-missing
case or (7) in the other case proves
$$
 C\ge \frac{\delta}{30720(D+1)} (\mu\nu^2/\delta)^D
 \quad\text{whenever}\quad T\ge 2(H\nu^2/\delta^2)^D .            \tag{8}
$$
Indeed $\nu/\delta\ge2$, so the right-hand budget covers $H^D L$,
and $16(192+1728D)\le30720(D+1)$ and
$8(20+288D)\le30720(D+1)$. With the finite words fixed, the largest
affordable $D$ lies within one of
$\log(T/2)/\log(H\nu^2/\delta^2)$. For positive numerator this gives
the lower power
$$
 G=\frac{\log(\mu\nu^2/\delta)}{\log(H\nu^2/\delta^2)} .           \tag{9}
$$
The factor $D+1$ costs no exponent since
$\log(D+1)/D\to0$. For every fixed $g<G$ the resulting bound is
$c_g T^g$ at all sufficiently large horizons. At finitely many smaller
horizons take independent fair draws on the first two classes. At the
last round, conditional on the past and forecast, the norm of the difference between the two possible
terminal ledger arrays is
$\sum_q f_T(q)\|e_1-e_2\|_1=2$. Their average norm is at least one.
Decreasing $c_g$ covers these horizons. All tape-uniform lower bounds
survive averaging any independent private tape.

## 4. From visitation rates to finite words

### 4.1. The data needed from one scalar walk

Use natural logarithms unless a base is shown. We say $(a,r)$ is
attainable horizontally, for $a>1$ and $r\ge0$, if along a sequence
$n\to\infty$ there are finite words satisfying
$$
 \begin{aligned}
 \log H/\log n,\ \log\mu/\log n&\longrightarrow a,\\
 \limsup \log m/\log n&\le a-1,\qquad
 \limsup\frac{-\log\rho}{\log n}\le r .
 \end{aligned}                                                     \tag{10}
$$
One may lower a guard and enlarge a cap, paying a vanishing error
in the displayed exponents. In fact $m\ge\mu/n$. We next prove a
way to obtain (10) that does not require the base walk to have
nonrepeating letters.

Consider a finite base word on $N$ ranks of mean length $F>0$.
Attach to each positive-probability entry an entry-measurable type $u$
and lower bounds
$g_+(u),g_-(u)>0$ on the two strict suffix probabilities given
the entry history. Suppose the expected type counts are $F P(u)$
for a probability distribution $P$ on finitely many types. Use any
other probability $Q$ supported on the support of $P$. Put
$$
 d_Q=\sum_{Q(u)>0}Q(u)\log\frac{Q(u)}{P(u)},\qquad
 R_\pm=\sum_{Q(u)>0} Q(u)\log\frac1{g_\pm(u)} .
$$
For any $\epsilon>0$ and sufficiently large $k$, independent
lexicographic substitution to depth $k$ produces a word on $N^k$
ranks with mean at least
$\tfrac12\exp(k(\log F-d_Q-\epsilon))$ and both guards at least
$\exp(-k(\max R_\pm+\epsilon))$.

To see this, replace each occurrence by a fresh subword, keeping
later sibling decisions hidden while that subword runs. Expected
counts of paths with specified types are $F^k\prod P(u_i)$, by
conditioning successively on parent occurrences. Keep only paths
of positive $Q$-mass whose averages of $\log(Q/P)$ and each negative
log guard are at most their respective $Q$-means plus $\epsilon$.
Under independent $Q$ draws an average with variance parameter $v$
has squared deviation of expectation $v/k$ by expansion. The chance
of exceeding the tolerance is at most $v/(k\epsilon^2)$ by bounding
the square from below on that event. The union of the three failure
events has probability below half for large $k$. On the kept set the
$P$-product dominates $e^{-k(d_Q+\epsilon)}$ times the $Q$-product.
This proves the count. At entry the types are known, and requiring
the same direction at all ancestors gives the product lower bound
by independence of their remaining continuations. Strict comparison
at first divergence is preserved by lexicographic order, including
when some other siblings carry repeated ranks. Deletions need no
future information.

### 4.2. A length cap with constant loss for a fixed seed

Suppose that along base sizes $N\to\infty$,
$$
 \liminf\frac{\log F-d_Q}{\log N}\ge a>1,
 \qquad \limsup\frac{\max R_\pm}{\log N}\le r .                   \tag{11}
$$
Choose the tolerances in Section 4.1 to have ratio to $\log N$
tending to zero and take $k$ sufficiently large at each size. If
needed, at each reached kept entry independently keep it with a
fixed probability to reduce the mean to a chosen value below the
available mean. The constants can be chosen so that the resulting
seed on $N_0=N^k$ ranks has mean $\mu_0>1$ with
$\log\mu_0/\log N_0\to a$ and guard cost at most $r+o(1)$ in these
log units. Fresh thinning decisions at entry preserve guards.

For a fixed such seed let its length variance be $v_0$. Substitute
independent copies to depth $b$ and let $Z_b$ count leaves, starting
at $Z_0=1$. Conditional on the previous generation the next count is
a sum of $Z_{b-1}$ independent seed lengths. Expanding its first two
moments gives
$$
 \mathbb E Z_b=\mu_0^b,\qquad
 \mathbb E Z_b^2/\mu_0^{2b}=1+v_0\sum_{i=1}^b\mu_0^{-i-1}
 \le 1+\frac{v_0}{\mu_0(\mu_0-1)}=:A_0.
$$
At least half the expectation comes from
$Z_b\ge\mu_0^b/2$, so Cauchy–Schwarz gives probability at least
$1/(4A_0)$ for that event. Cap at $B=\lceil\mu_0^b\rceil$ leaves,
retaining the first ones. The mean is at least $\mu_0^b/(8A_0)$.
The guard is still at least the $b$-th power of the seed guard.
Taking $b$ large for this fixed seed makes the logarithms of these
constant losses negligible relative to $\log N_1$ for $N_1=N_0^b$.
This yields a capped word with $\log B,\log\mathbb E\min(Z_b,B)$
both equal to $(a+o(1))\log N_1$.

### 4.3. Spreading repeated ranks without erasing all returns

Fix this capped word and independently substitute it $t$ more times.
A subtree of height $i$ has physical width $W_i=(2N_1)^i$,
starting at $W_0=1$. Give each rank its own consecutive interval
of $2W_{i-1}$ sites in a parent. Each occurrence of that rank places
its subtree of width $W_{i-1}$ at a fresh uniform offset from
$0$ through $W_{i-1}-1$ inside the interval. The order of distinct
coarse ranks is preserved. Exposing offsets at the corresponding
entries gives no information on the unused word continuations.

Fix the word choices and the offsets on the path of any one leaf.
At the first divergence from that path in a parent of height $i$,
there are at most $B$ earlier sibling subtrees of at most $B^{i-1}$
leaves each. For each such leaf the sibling offset is independent
and uniform even after fixing internal offsets in that sibling.
Thus its chance to coincide with the specified leaf is at most
$1/W_{i-1}$. The conditional expected number of earlier coincidences
is at most
$$
           B\sum_{j=0}^{t-1}(B/(2N_1))^j.
$$
For large $N_1$, $B/(2N_1)\ge2$ because $a>1$. The sum including
the prefactor is at most $2B(B/(2N_1))^{t-1}$. Keep the first
$m=\lceil4B(B/(2N_1))^{t-1}\rceil$ occurrences of each physical
site. The preceding expectation divided by $m$ bounds the chance
of rejection by $1/2$. This conditioning on whole word choices
is used for counting alone. The test for retention actually uses
only the past and the current site. It preserves the strict guards
with the same product guarantee.

We have $n=(2N_1)^t$, cap $H=B^t$, mean at least half the $t$-th
power of the previous mean and $\log m\le t\log(B/(2N_1))+\log(9N_1)$.
Taking $t$ large after $b$ and then taking a diagonal sequence over
base sizes gives (10). In particular the constant spatial factor two
costs $\log 2/\log N_1\to0$ per level. This finishes the proof that
(11) suffices.

## 5. A discrete tilt for an ordered pair of walks

### 5.1. The conditional law of the gap

Let $U,V$ be independent simple symmetric walks starting at zero.
For a realized upper path $U$ of length $t$, set
$$
 A_t=\{V_i\le U_i\text{ for }1\le i\le t\},\quad
 R_t=2+U_t-V_t,\quad M_j(t)=\mathbb E_V[\mathbf1_{A_t} R_t^j]
 \quad(0\le j\le3).
$$
Write $P_t=M_0(t)$, $b_t=M_0(t)/M_1(t)$ and abbreviate the time
argument when the step is understood. These moments refer to an
auxiliary pair of walks, distinct from the number of schedule leaves.
There is always a surviving lower walk (all negative steps), and
$0<b_t\le1/2$ since the gap on survival is a positive even integer.

If the next upper step is $e=\pm1$, the only way to be newly killed
is to have gap zero. For positive powers this contributes zero even
without the new indicator. Averaging the two possibilities for the
lower step gives the exact updates
$$
 \begin{aligned}
 M_1'&=M_1+eM_0,\\
 M_2'&=M_2+2eM_1+2M_0,\\
 M_3'&=M_3+3eM_2+6M_1+4eM_0 .
 \end{aligned}                                                     \tag{12}
$$
Each updated positive moment is at least half the old one, by the
lower step equal to $e$.

The conditional distribution of $R_t/2$ under survival is log-concave
on the positive integers, meaning consecutive support and
$p_i^2\ge p_{i-1}p_{i+1}$. Initially it is a point. A step adds
adjacent masses, divides by two and truncates to positive integers.
To check the addition, expand
$(p_i+p_{i-1})^2-(p_{i-1}+p_{i-2})(p_{i+1}+p_i)$.
The two usual log-concavity differences are supplemented by
$p_i p_{i-1}-p_{i-2}p_{i+1}\ge0$, by decreasing adjacent ratios
on the support, or by a zero outer factor at its boundary. The
opposite step is the same addition shifted. Truncation preserves
these properties.

For a positive integer variable $N'$ with such masses let
$t_i=\Pr(N'\ge i)$ for $i\ge1$. The ratios $t_{i+1}/t_i$ for $t_i>0$
decrease weakly. Indeed $t_i/p_i$ on the support is the sum of one
and products of consecutive adjacent ratios, decreasing with $i$,
and before the support $t_{i+1}/t_i=1$. Hence
$t_{i+j+1}\le t_{i+1}t_{j+1}$ by multiplication, also past the end.
Summing over $i,j\ge0$ gives
$\mathbb E[N'(N'+1)]/2\le(\mathbb E N')^2$. Applied to $R_t/2$
this and Cauchy–Schwarz imply
$$
 u=\frac{M_1^2}{M_0 M_2}\in[1/2,1],\qquad
 v=\frac{M_2}{b_t M_3}\in(0,u].
 \tag{13}
$$
For the latter inequality use $M_2^2\le M_1M_3$.

### 5.2. A predictable change of law and its error bounds

Let $\theta=23/30$, or $3/4$ for the original-tilt comparison (the estimates in this subsection and the next also hold for $1/2\le\theta\le1$). Denote the fair upper law by $P^{\mathrm w}$ and use
the auxiliary law $Q^{\mathrm w}$ with next-step probabilities
$(1+e\theta b_t)/2$. All conditional moments in (12) continue to
use a fair independent lower walk. Only the distribution of upper
paths has changed. Below $\mathbb E_*$ denotes this tilted expectation.
The estimates are uniform as the integer walk length grows.

We first show
$$
 \mathbb E_* b_t^j=O\!\left((\log(t+2)/(t+1))^{j/2}\right)
 \quad(j=1,2,3).                                                     \tag{14}
$$
By using the same uniform draws for the signs, the tilted upper path
dominates a fair walk pointwise. A fair walk $W_t$ has
$\Pr(W_t\ge h)\le e^{-h^2/(2t)}$ for $t>0$ and $h>0$.
Indeed $\mathbb E e^{z W_t}=(\cosh z)^t\le e^{tz^2/2}$
since $(2i)!\ge 2^i i!$ term by term. Divide the expectation by
$e^{zh}$ and take $z=h/t$. Reflection gives the negative tail.
Thus the event $U_t<-\sqrt{12t\log(t+2)}$ has probability at most
$(t+2)^{-6}$.

For a fixed upper path, the survival probability conditional on
$V_t=i$ is nonincreasing in the attainable endpoint $i$. To couple
the bridges, put the positive steps at the first $(t+i)/2$ sites of
a uniform permutation of time indices. A larger endpoint raises the
whole path. Consequently the distribution of $V_t$ under survival
is stochastically smaller than the fair distribution truncated just
at $V_t\le U_t$. For any lower tail this follows by multiplying the
truncated masses by a decreasing function and renormalizing. Two
decreasing functions have nonnegative covariance, since the average
product of their differences on two independent copies is twice
their covariance.

Here are quantitative details of the endpoint truncation. For large
$t$ put $B=\sqrt{12t\log(t+2)}$ and $h=\lfloor t/(100B)\rfloor$.
If $w=U_t\ge-B$, compare each fair endpoint mass at $i=w-2j$,
$0\le j<h$, to its mass $2h$ units lower. All endpoints used are
in range for large $t$ since $B+4h<t$. The ratio for a downward
step of two is $(t+i)/(t-i+2)$. Over these comparisons it is at
least $1-(2B+8h+2)/t\ge1-4B/t$ for large $t$, since $h/B\to0$.
The product over $h$ steps is at least $1-4hB/t\ge1/2$, by expanding
or inducting on $h$ in $(1-z)^h\ge1-hz$ for $z\in[0,1]$.
The second group of $h$ endpoints therefore has at least half the
mass of the first. At least one third of the truncated probability
has gap at least $2h$, and the same holds under survival. Hence
$1/b_t\ge2h/3$ on this upper-path event. On the exceptional event
use $b_t\le1/2$. Enlarging fixed constants for small $t$ proves (14).

It follows by comparison with integrals, or by grouping
$2^j\le t<2^{j+1}$, that
$$
 \mathbb E_*\sum_{t<N} b_t^3=O(1),\qquad
 \mathbb E_*\sum_{t<N} b_t^2=O(\log^2(N+2)),\qquad
 \mathbb E_*\sum_{t<N} b_t=O(\sqrt{N\log(N+2)}).
 \tag{15}
$$
In those groups the bounds are constant multiples of
$(j+1)^{3/2}2^{-j/2}$, $j+1$ and $\sqrt{j+1}\,2^{j/2}$
respectively. The first series converges by eventual geometric decay.

### 5.3. The length scale of the conditional moments

Set $S=M_2/M_1$, $J=M_3/M_1$ and $K_N=\mathbb E_*\sum_{t<N} b_t^2$.
We prove
$$
 \mathbb E_*\log S(N)=\tfrac12\log N+o(\log N),\qquad
 \mathbb E_*\log J(N)=\log N+o(\log N).                             \tag{16}
$$
The lower bounds follow from $J\ge S^2$, $S\ge1/b_t$ and the
high-probability bound just proved, since both logarithms are
nonnegative. For the upper bounds we record a useful control on
very small $M_1$. Write $b=b_t$. By (12) and (13) the relative
increments of $M_1,M_2,M_3$ are
$$
 eb,\qquad 2eu b+2u b^2,\qquad 3ev b+6uv b^2+4euv b^3 .
$$
All are $O(b)$ uniformly and at least $-1/2$. Taylor's formula
$\log(1+x)=x-x^2/2+O(|x|^3)$ is uniform for $x\ge-1/2$, since
the third derivative is bounded there. With
$\mathbb E_*[e\mid U_{0:t}]=\theta b$ and $e^2=1$, the three
conditional drifts of $\log M_1,\log S,\log J$ are respectively
$$
 \begin{aligned}
 &(\theta-1/2)b^2+O(b^3),\\
 &F(u)b^2+O(b^3),& F(u)&=(2+2\theta)u-2u^2-\theta+1/2,\\
 &G(u,v)b^2+O(b^3),& G(u,v)&=(6u+3\theta)v-9v^2/2-\theta+1/2.
 \end{aligned}                                                     \tag{17}
$$
For example the squared leading increment for $M_3$ is $9v^2b^2$,
and subtracting the log drift of $M_1$ gives the last two terms
of $G$. The errors sum to $O(1)$ in expectation by (15).
The concave quadratic $F$ is at least one at both endpoints of
$[1/2,1]$, so $K_N\le\mathbb E_*\log S(N)+O(1)=O(\log(N+2))$,
using the deterministic bound $S(N)\le2N+2$.

Subtract the conditional means from the increments of $\log M_1$.
The centered sum has second moment $O(K_N)$ because the increments
are $O(b_t)$ and cross terms vanish by conditioning on the earlier
history. Its expected absolute value is $O(\sqrt{K_N})$. The
nonnegative leading drift in (17) and the summed error imply
$\mathbb E_* (-\log M_1(N))_+=o(\log N)$. Also
$\mathbb E_*|U_N|=O(\sqrt{N\log(N+2)})$ by subtracting
$\sum_{t<N}\theta b_t$ from the upper walk. Its centered sum has
second moment at most $N$ by the same cross-term argument, and (15)
bounds the predictable sum.

At time $N$ put $B_N=\sqrt{12N\log(N+2)}$ and
$A=2+|U_N|+B_N$. On $|V_N|\le B_N$ the surviving gap is at most
$A$. The remaining contributions to $M_j$, $j=2,3$, are bounded by
$2(2N+2)^j(N+2)^{-6}\le1$ for large $N$, by the fair-walk tail.
Thus $M_j/M_1\le A^{j-1}+1/M_1$.
The logarithm is at most $(j-1)\log A+\log 2+(-\log M_1)_+$,
and $\mathbb E_*\log A\le\log\mathbb E_* A\le
\tfrac12\log N+o(\log N)$. Here log concavity follows directly
from $\log x\le\log a+(x-a)/a$ with $a=\mathbb E_* A$.
This proves (16).

### 5.4. Additional restrictions on the third moment

In this subsection let $N'=R_t/2$ under the surviving law at a fixed profile,
$m=\mathbb E N'=1/(2b_t)$, and $T_i=\Pr(N'\ge i+1)$ for integers $i\ge0$.
The symbol $N'$ here is a positive integer random variable, not the length of
the upper path. Put $x_j=\mathbb E (N'/m)^j$, so $x_2=1/u$ and $v=x_2/x_3$.
The following two envelopes are uniform, with absolute constants in their errors:
$$
 {1+q\over 1+3q+2q^{3/2}}-O(b_t)\le v\le
 \min\left(u,{1\over3(1-\sqrt{1-1/(2u)})}\right)+O(b_t),\qquad q=1/u-1.
 \tag{17a}
$$

**Lower bound for the third moment (upper envelope for $v$).**
Give $I=i$ probability $T_i/m$. On its support set
$J=(I+1)/m$ and $Z=\sum_{j\ge0}T_{I+j}/(m T_I)$.
Tail submultiplicativity from Section 5.1 gives $0\le Z\le1$.
Write $h=\mathbb E J=\mathbb E Z=(\mathbb E[(N')^2]+m)/(2m^2)$
and $A=\mathbb E[JZ]=\mathbb E[N'(N'+1)(N'+2)]/(6m^3)$.
Indeed $\sum_{i,j:i+j=n}(i+1)=(n+1)(n+2)/2$ in the latter tail sum.
Also $\mathbb E J^2\le2A$ since $(i+1)^2\le(i+1)(i+2)$.
By Cauchy–Schwarz applied to centered variables,
$A\ge h^2-\sqrt{(2A-h^2)h(1-h)}$.
If $A<h^2$, square and rearrange to $A^2-2hA+h^3\le0$.
If $A\ge h^2$, use $h\ge1-\sqrt{1-h}$. In both cases
$A\ge h(1-\sqrt{1-h})$. Now $1/(2u)\le h\le1$ and
$x_3=6A-3x_2/m-2/m^2$, giving
$x_3\ge (3/u)(1-\sqrt{1-1/(2u)})-O(1/m)$.
Here and below reciprocals can be taken with a uniform $O(1/m)$ error:
$x_3\ge1$ by Cauchy–Schwarz twice and all comparison denominators
on $u\in[1/2,1]$ are bounded away from zero. This gives the upper envelope.

**Upper bound for the third moment (lower envelope for $v$).**
Given $N'=n$, take $W$ with density $e^{-w}w^{n-1}/(n-1)!$ on
$w>0$. Integration by parts gives its first three raw moments
$n,n(n+1),n(n+1)(n+2)$. Its unconditional density $f$ is log-concave.
To see this write $f(w)=e^{-w}\sum_{j\ge0}p_{j+1}w^j/j!$, with
$p_n$ the log-concave probabilities in Section 5.1. For $w>0$ give
$D=j$ probability proportional to the summand. Differentiating the
finite polynomial gives $(\log f)''=(\operatorname{Var}D-\mathbb E D)/w^2$.
For $\mathbb E D>0$ the size-biased variable ($j$ times the mass at $j$,
divided by $\mathbb E D$) is stochastically at most $D+1$. The ratio
of their masses on common support is proportional to
$p_{j+1}/p_j$, decreasing there. Any noncommon lower atom favors the
size-biased law and any noncommon upper atom favors the shifted law.
Thus the difference of the masses changes sign at most once, from
positive to negative, implying the claimed tail order. It gives
$\mathbb E D^2\le(\mathbb E D)(\mathbb E D+1)$; the zero-mean
case is immediate. This proves log-concavity also on the real line
when the density is extended by zero.

For clarity, any real log-concave density $f$ of mean $m_0$, nonzero
variance $s^2$ and finite third moment has centered third moment at
most $2s^3$. Compare it to the density $f_0$ of $m_0-s$ plus an
exponential of mean $s$. The two densities have equal moments of
orders zero, one and two. To the left of $m_0-s$ their difference
$f-f_0$ is nonnegative. On the right, its nonnegative set inside the
support is an interval since $\log f_0$ is affine and $\log f$ concave.
Thus the sign sequence is contained in $+,-,+,-$. Unless the densities
agree almost everywhere, fewer than three actual sign changes contradict
the equal moments: a polynomial of degree at most two with simple roots
at those changes and the appropriate overall sign has strictly positive
integral against the difference. With three changes, the monic cubic
whose roots are at the transitions has nonpositive integral. The lower
moments cancel, leaving $\int w^3(f-f_0)\,dw\le0$. The reference centered
moment is $2s^3$ by integrating powers of the exponential. Intervals
of zero difference allow any transition point in the intervening gap.

Apply this to $W/m$, of mean one and variance $q+1/m$. Then
$x_3\le\mathbb E(W/m)^3\le1+3(q+1/m)+2(q+1/m)^{3/2}$.
On $0\le q\le1$, $m\ge1$, the error from replacing $q+1/m$ by $q$
is $O(1/m)$ by the bounded derivative. This proves the other envelope.

### 5.5. A rational lower minorant and the entropy identity

Use $\theta=23/30$, $\lambda=8/75$ for the new construction.
The following finite arithmetic specifies the entire minorant; it is
included to make the proof reproducible without numerical square roots.
For nonnegative rational $x$, let $H(x)=\lceil10^7\sqrt{x}\rceil/10^7$,
obtained as the least nonnegative $j/10^7$ with $j^2\ge10^{14}x$.
Partition $[1/2,1]$ into 1000 closed intervals with endpoints
$L=(1000+i)/2000$, $U=L+1/2000$, $i=0,\ldots,999$.
For each set $q_L=1/L-1$,
$$
 L_v={1+q_L\over1+3q_L+2q_L H(q_L)},\quad
 U_v=\min\{U,1/[3(1-H(1-1/(2U)))]\},\quad
 v_c=\min\{U_v,\max\{L_v,(2U+\theta)/3\}\}.
$$
The lower envelope in (17a) increases with $u$: its reciprocal
$1+(2q+2q^{3/2})/(1+q)$ increases with $q$. The upper envelope
increases as well. Thus the true $v$ is within $O(b_t)$ of this
interval. Since $G$ in (17) increases with $u$ for $v\ge0$, and is a
concave quadratic in $v$ with vertex $(2U+\theta)/3$ at $u=U$, its
upper bound is $G(U,v_c)+O(b_t)$. Bounded first derivatives absorb
clipping error. The concavity of $F$ gives a certificate for
$F(u)-\lambda G(u,v)$, uniformly at each step, namely $m_*-O(b_t)$,
where $m_*$ is the least over the cells of
$\min(F(L),F(U))-\lambda G(U,v_c)$. Explicit finite-identity pseudocode:
initialize the minimum at cell 0, for each integer $i=1,\ldots,999$
compute the same rational and replace the minimum only if smaller.
Using the formulas above and integer squares gives
$$
 m_*=11144026905196271715337/12525572222910642196125
 \quad (i=999).
$$
For independent reproduction the verifier implements these six rational
operations per cell, including directed square-root rounding. Comparing
the accumulated drift of $\log S-\lambda\log J$ to (16), and absorbing
$\sum\mathbb E_* O(b_t^3)=O(1)$, gives
$\limsup K_N/\log N\le(1/2-\lambda)/m_*<4421/10000$.
Also $F(u)\le1+\theta^2/2$ by completing the square, hence
$\liminf K_N/\log N\ge1/(2+\theta^2)=900/2329$ via $\log S$.
For the original $\theta=3/4$ exactly the same cell computation
with $\lambda=2023/20000$ gives $\limsup K_N/\log N<4453/10000
<112/247$. No convergence of $K_N/\log N$ is assumed.

Use any subsequential limit $k$ along odd $N$; it exists since the
ratios are bounded, by successive bisection. Expanding
$\log(1+e\theta b)$ with conditional $\mathbb E_*e=\theta b$ shows
that the log likelihood cost per step is $\theta^2 b^2/2+O(b^3)$.
Since $P_N=b_N M_1(N)$, $1/b_N=u S(N)$, and $1/2\le u\le1$, equations
(15)–(17) prove along this same subsequence
$$
 \mathbb E_*\log(Q^{\rm w}/P^{\rm w})=(\theta^2 k/2+o(1))\log N,\qquad
 \mathbb E_*[-\log P_N]=(1/2-(\theta-1/2)k+o(1))\log N . \tag{19}
$$
These expectations are used only for counting, not as pathwise guards.

## 6. A finite horizontal word from a stationary peak walk

### 6.1. Environment seen from a peak

Start at a peak at site zero with slopes $a_j=h_{j+1}-h_j=\pm1$
on integer edges, $a_{-1}=1$, $a_0=-1$ and independent fair
exterior signs. At each visited peak lower its height by two and
slide uphill in a freshly chosen fair direction until the next peak.
Record positions $P(t)$ before each update. This is the stationary
peak construction for binary sign preservation. We give the details
because the counting law depends on what is available at entry.

At a right move of length $i\ge1$, the exterior signs to the right
were $i-1$ pluses and then a minus, an event of probability $2^{-i}$.
The left exterior signs at the new peak, read starting with the
nearest exterior edge in the original orientation, now start with
$i-1$ pluses and one minus followed by independent fresh signs.
Averaging in $i$ makes this a fair independent string, independent
of the right unused tail, which has the original law. The two new
central slopes are the prescribed peak slopes. Reflecting the
positions and negating slopes gives the left-move calculation.
This proves stationarity by induction at deterministic times.
The probability of never finding a peak on a given step is zero
since the probability of an infinite run of fair signs is zero.
In particular the jump magnitude $J_t$ has law $\Pr(J_t=i)=2^{-i}$.

### 6.2. Strict one-sided excursions

Use local coordinates at a current peak. Let $E_R^+$ mean a later
position at least $R$ is reached before any later nonpositive position.
Define $E_R^-$ by reflection. Almost surely given the entry profile and past,
$$
 \Pr(E_R^+\mid\text{entry})=\tfrac12
 \Pr\left(\sum_{j=1}^i \zeta_j\le\sum_{j=1}^i a_j
                 \text{ for }1\le i<R\right)                       \tag{20}
$$
for independent fair signs $\zeta_j$. The other direction uses the
outward signs $-a_{-1-j}$. For $R=1$ the first move suffices.

For $R\ge2$ first require the right move. Consider the auxiliary
excursion on $[0,R]$, truncating slides at the endpoints and forcing
a left departure after lowering at $R$. End at zero. Up to the
first endpoint encounter this records precisely the same success
or failure, including overshoots. If $N_j$ counts departures at site
$j$, the current edge $j$ has slope $a_j+2N_j-2N_{j+1}$, with the
initial slopes here denoted by $a_j$. Each update preserves unit
slopes. Departure at zero occurs once, so $N_1\le1$ and
$N_{j+1}\le N_j+1$. These bounds are finite, and an interior
peak or the right endpoint always permits the next update. Hence
the excursion returns to zero. At return the leftmost edge has
slope $-1$, giving $N_1=1$.

A right crossing of edge $j$ leaves slope $+1$. On the first
crossing back the slope is $-1$. Until crossing back, only a
departure at $j+1$ can change this edge, and exactly one is required
between the crossings, counting the return move if it starts there. This also covers
sites crossed in transit without initially stopping there. Thus a
zero departure count forces every farther count to be zero. At the
last departure from an interior site $j$ with positive count, a left
choice leaves its right edge at $+1$. Returning to $j$ from the left
would force another departure by the crossing argument on edge $j-1$.
A right choice leaves the right edge at $-1$ after the necessary
return crossing. That crossing must end to the left of $j$, since a
stop at $j$ would force another departure. A later entry from the left
is again impossible. Consequently the final right-edge slope at $j$
is the sign specified by its last coin, plus for a left choice and
minus for a right choice.

Preassign each site an independent stack of fair coins. From $N_1=1$
and
$$
 N_{j+1}=N_j+(a_j-\zeta_j)/2
$$
until extinction, the last index $N_j$ uses only the profile and
stacks strictly to the left. The selected coin at $j$ is therefore
fresh. Extend by unused independent signs after extinction.
Reaching $R$ means $N_R>0$, since a visit to the right endpoint is
followed by a departure. The counts change by at most one, so
positivity up to $R$ is exactly the set of partial-sum inequalities
in (20). This proves the formula.

At a deterministic time the two exterior strings are independent
and fair by Section 6.1. Moreover $\Pr(E_R^\pm)\le1/\sqrt R$.
To see this, the difference of the two fair walks in (20) divided
by two has steps $-1,0,1$ with probabilities $1/4,1/2,1/4$.
Reflecting the path after its first hit of $-1$ pairs paths that
hit and finish nonnegative with paths ending at most $-2$.
Symmetry leaves just the masses at zero and one for survival.
At time $l=R-1$ these are each at most
$4^{-l}\binom{2l}{l}$, since the endpoint is the sum of $2l$
fair signs divided by two. The latter bound is at most
$(l+1)^{-1/2}$ by induction from one, since the ratio of successive
central masses is $(2l+1)/(2l+2)$ whose square is at most
$(l+1)/(l+2)$. Multiply the two-mass bound by the first coin
probability.

### 6.3. Segment normalization

For integer $m'\ge2$, start a segment at time zero. End each segment
just before the first entry displaced at least $m'$ from its starting
position, making that entry the next start. Retain times
$0,\ldots,H_0-1$ for a finite $H_0$, and let $L_0$ count nonempty
segments. Each position relative to its segment start plus $m'$
is in $[2m'-1]$. Record at each entry the two outward strings of
length $N=2m'-1$ as its type. Requiring $E_{2m'}^\pm$ guarantees
strict order of the whole remaining segment in the chosen direction.
The excursion may continue beyond the segment, but reaching distance
$2m'$ from any position inside the segment already forces exit.
An earlier cutoff only shortens the suffix. Thus $g_\pm$ can be
taken to be one half the respective survival probabilities in (20).

Here is the cost in segments. At a completed right exit take
$h=\lfloor m'/2\rfloor$ unit cuts just to the right of the
segment start. At the last right crossing of any one of these
cuts, from time $t$ to $t+1$, all positions through exit after
$t$ are larger than $P(t)$, and the exit is at least $h$ farther
right. Hence $E_h^+(t)$ holds. A step serves at most $J_t$ such
cuts. A left exit uses the reflected cuts and $E_h^-(t)$.
Steps charged to distinct segments are disjoint, so
$$
 h(L_0-1)\le\sum_{t=0}^{H_0-1}J_t
       (\mathbf1_{E_h^+(t)}+\mathbf1_{E_h^-(t)}).
$$
For $l=\lceil\log_2 m'\rceil$, each summand has expectation
at most $2l/\sqrt h+2(l+2)2^{-l}$ by splitting at $J_t=l$ and
summing the geometric tail. No jump-event independence was used.
This gives $\mathbb E L_0\le1+O(H_0(1+\log m')(m')^{-3/2})$ with
an absolute constant.

Finally make **one finite word law**. Mix the possible segment
starts and their initial windows of slopes of radius $4m'$ with
weights equal to their occurrence probabilities divided by
$\mathbb E L_0$. Simulate a fresh segment from that window, stopping
on exit or at its remaining time budget. The window suffices to
decide truncated slides and all type strings throughout the segment.
A segment start at a fixed time is decided by the initial profile
and preceding coins. Conditioning on that event and window leaves
the future coins independent and fair. The resulting finite mixture
therefore has mean $F=H_0/\mathbb E L_0$ and expected counts of
each type equal to its total expected count at deterministic times
divided by $\mathbb E L_0$. This uses linearity over starts, without
sampling a realized path with inverse random segment count.
By stationarity the type law in Section 4.1 is exactly the product
of two fair sign strings. Taking $H_0=(m')^2$ gives
$\log F\ge(3/2-o(1))\log N$.

Use for $Q$ two independent copies of the tilted law of Section 5.
The log likelihood ratios add. Each negative log guard is its own
negative log survival plus $\log 2$. Equations (19) and (11) now
give the attainable pair
$$
     a=\tfrac32-\theta^2 k,\qquad r=\tfrac12-(\theta-\tfrac12)k,
     \qquad 900/2329\le k\le4421/10000 .                            \tag{21}
$$
Here $a>1$ on the entire interval. The change of law is a counting
argument within the construction. All actual segment choices use
the fair peak walk.

## 7. Matching the return count in the ternary game

For $1\le k_0<d$ put $w=\lfloor\log_2\binom{d}{k_0}\rfloor$.
Take the first $2^w$ binary strings with $k_0$ zeros in increasing
lexicographic order. At each strict binary prefix draw a fresh
independent fair sign when first needed for an outgoing one. Map
zeros to zero and ones to their prefix signs. Order the signed
strings by $-1<0<1$. Different source strings have different zero
positions. Each has $2^{d-k_0}$ possible signed labels, giving
$P=2^{w+d-k_0}$ ranks. At any current string all signs for its
zero positions are still hidden. Using one earlier would require
an earlier source with a one at that prefix, contradicting the
order. Giving all these signs the specified direction sends every
later string strictly to that side at its first difference. Thus
$\tau=2^{-k_0}$ works and the number of visits is $2^w$.

Independent lexicographic substitution multiplies counts, widths
and guards, as in Section 4.1. Distinctness is preserved because
siblings have different labels on every realization. In units of
$\log_2(P/\tau)=w+d$ the two rates of a vertical word are
$$
                   z_i=\frac{w}{d+w},\qquad s_i=\frac{k_0}{d+w}.
$$
Any point $(z,s)$ on a segment between two such rate pairs can be
used at a growing budget $E$. For a convex combination with weights
$1-\lambda,\lambda$, take the ceilings of
$(1-\lambda)E/(d_1+w_1)$ and $\lambda E/(d_2+w_2)$ copies.
The log visit count is $zE+O(1)$, the log alphabet size
$(1-s)E+O(1)$, and the negative log guard $sE+O(1)$, all base two.

Use (21) and write $e=1+r$, $z=(a-1)/e$ and $v_h=a/e$.
At the two ends of the certified $k$ interval, in *decreasing* $k$ order,
the pairs $(z,v_h)$ are
$$
 (2161291/12438960,11161291/12438960),\qquad (1271/6507,5929/6507).
$$
Both $z$ and $v_h$ have a numerator affine in $k$ and the same positive
affine denominator $e$. Therefore $(z,v_h)$ is on the straight segment
joining these pairs: write $k$ as a convex combination of its endpoints
and weight each endpoint by its coefficient times its denominator.
The two code points bracketing this segment are
$$
\begin{array}{c|r|r|r|r}
 d&k_0&w&z_i&s_i\\ \hline
262144&8708&55116&13779/79315&2177/79315\\
262144&10516&63646&31823/162895&5258/162895 .
\end{array}
$$
Each floor is exact: the integer $B=\binom{d}{k_0}$, computed as
$B_0=1$, $B_j=B_{j-1}(d-j+1)/j$ up through $j=k_0$, satisfies
$2^w\le B<2^{w+1}$ in both rows. The binomial is an integer at every
step by Pascal's identity or counting subsets. Coverage is the rational
comparison $13779/79315<2161291/12438960<1271/6507<31823/162895$.

At the actual $z$ interpolate between these two code points, with
$s=s_1+(s_2-s_1)(z-z_1)/(z_2-z_1)$. Use budget $E=e\log_2 n$.
The log visit count is $(a-1+o(1))\log_2 n$. If this is smaller
than $\log_2 m$, add just enough copies of the second code: the
additional cost is $o(\log n)$ by (10) and $w_2>0$. Lower the
horizontal guards if necessary to cost $(r+o(1))\log_2 n$. The two
scale budgets in Section 2 now both give $\log(1/\delta)/\log n\to e$;
$\log(1/\tau)/\log n\to se$. Equation (9) with $\nu=\tau$
gives the rate $(1+u_*)/(2+u_*)$, $u_*=v_h-2s$. The factor two is
essential: the block length changes with the guard. Since $u_*$ is
affine in $z$ and the rate is increasing in $u_*>0$, the minimum
is reached at an endpoint of the horizontal segment. Direct substitution
gives the endpoint powers
$$
 128112573425731/197649106348099,\qquad 419826203923/647173496083 .
$$
Consequently
$$
 \liminf_{T\to\infty}{\log V_3(T)\over\log T}
 \ge {128112573425731\over197649106348099}
 > {842870\over1300547} > {81\over125}. \tag{23}
$$
Select finite words first for any strictly smaller exponent, then let
the affordable recursion depth grow. There is no endpoint-constant claim.

## 8. A simpler word with a spare fixed-probability class

For $K\ge4$ the noise factor in (9) is one. An ordinary symmetric
walk suffices for the horizontal word. For integer $b\ge2$ start
at zero and make independent unit steps until first hitting $-b$
or $b$. Write $\sigma$ for the hitting time and keep positions
before $\min(\sigma,b^2)$, starting with zero. Use the $2b-1$
interior ranks. Conditional on entry at $i$, a first move right
followed by hitting $b$ before returning to $i$ guarantees a strictly
larger suffix, also if the cutoff intervenes. From $i+1$ that chance
of hitting $b$ first is $1/(b-i)$. Indeed on an integer interval
the hitting probability averages its two neighbors, so successive
differences are equal and the boundary values are zero and one.
Absorption occurs with probability one since any consecutive
$2b$ right steps force absorption and disjoint groups of these
steps are independent. For the opposite direction use $1/(b+i)$
after the left step. Thus $1/(4b)$ is a common guard.

The expected length is at least a constant times $b^2$. For
$h=\lfloor b^2/2\rfloor$ the stopped walk has mean square
$\mathbb E\min(\sigma,h)\le h$ at time $h$, since at each
unstopped step the conditional square increase is one and afterwards
it is zero. Hence $\Pr(\sigma\le h)\le h/b^2\le1/2$, so the
expected length is at least $h/2$. Apply Section 4.3 to spread
returns, with $B=b^2$ and $N_1=2b-1$, taking $b$ sufficiently
large and then $t$ large. This proves (10) with $(a,r)=(2,1)$.

In Section 7 use even $d$ with $k_0=d/2$. The central binomial
coefficient is the largest, by the ratio of adjacent coefficients,
so $2^d/(d+1)\le\binom d{d/2}\le2^d$ by summing the row. Thus
$w/d\to1$. With $d$ the smallest even integer providing $2^w\ge m$,
we have $d/\log_2 m\to1$. Indeed $d\ge\log_2 m$ and the failed
previous even integer gives
$d-2-\log_2(d-1)-1<\log_2 m$ for large $m$.
Consequently $\log(P/\tau)=(2+o(1))\log n$ since
$\log m/\log n\to1$. The horizontal cost also has exponent two.
With $\nu=1$ equation (9) tends to $(2+2)/(2+4)=2/3$.
This proves the lower-power claim for every fixed $K\ge4$.

## 9. A sharper dimension dependence for many labels

### 9.1. A tree with a deterministic cap

Let $A=K-1\ge3$, $p=3/8$, $t_0=1-p=5/8$,
$\eta=3/40$, $\alpha=3/5$, $c_0=\alpha-\eta=21/40$ and $B=32$.
Here $p$ is a child inclusion probability. Define $b=pA$.
At every node keep each of the $A$ ordered children independently
with probability $p$. Visit them in index order. In child $i$
a normalized spatial vector has form $(1-\eta)e_i+\eta r$ for a
vector $r$ in the $A$-coordinate simplex. Compose the maps along
each path to depth $s$, starting inside the leaf with a uniform
vector. Use only the first $N$ reached leaves,
where $1\le N\le b^s$ is an integer specified before play.
Traverse the full potential tree in fixed depth-first order with
zero mass whenever an ancestor is absent or the cap has been reached.
Even at such nodes the independent inclusion coins are drawn.
A skip always means a failed original Bernoulli coin. The incoming
history is taken before the node's coins, without conditioning on
a nonempty subtree. No future subtree sizes are disclosed.

The uncut count has the branching process of Section 4.2 with mean
offspring $b>1$ and variance $Ap(1-p)$ by independent Bernoulli
addition. Thus the uncut count is at
least $b^s/2$ with probability at least $1/(4A_0)$ for
$A_0=1+Ap(1-p)/(b(b-1))$. On this event at least $N/2$ leaves
remain after capping. Hence the expected capped count $M$ is at least
$N/(8A_0)$. This permits using the
mean branching rate in both the count and the deterministic budget.

### 9.2. One normalized price at a node

Condition on the incoming history. Keep the original label of a
price even when its normalized representative $q$ in this simplex
coincides with that of another price. Forecaster mass is represented
by the mean weights of Section 2.2. Let $H_i$ be mass at this label
in child $i$, $H'=\sum H_i$, and let $T'$ be the vector sum of mass
times (normalized mean minus $q$) throughout the node. Write
$C'=\mathbb E\|T'\|_1$. The sum of coordinates of each balance is
zero, so its total negative and positive parts both equal half its
norm.

First suppose every $q_i<\alpha$. Discard this label at the node.
To bound the discarded mass put
$$
 F'=\sum_i H_i\sum_{j>i}q_j,\qquad
 G'=\sum_i H_i\sum_{j<i}q_j.
$$
For a skipped coordinate $j$ the pure children supply no mass in
that coordinate. Summed over skipped coordinates the perturbations
supply at most $\eta H'$. Their deficits therefore bound the sum of
$H_iq_j$ over $i<j$ and skipped $j$ up to $\eta H'$.
Each such skip is independent of $H_i$. Consequently
$t_0\mathbb E F'\le C'/2+\eta\mathbb E H'$.
The vector with components $z_i=\sum_{j<i}q_j-\sum_{j>i}q_j$
satisfies $|z_i|\le1$ and $\sum_i q_i z_i=0$ by pair cancellation.
Testing the pure child ledger with $z$ gives $G'-F'$, and changing
from pure to perturbed means costs at most $2\eta H'$ in norm.
Thus $\mathbb E(G'-F')\le C'+2\eta\mathbb E H'$. Since
$F'+G'\ge(1-\alpha)H'$,
$$
 [1-\alpha-2\eta(1+1/t_0)]\mathbb E H'
 \le (1+1/t_0)C',\qquad
                     \mathbb E H'\le260 C'.                           \tag{24}
$$
The bracket is $1/100$ and the right coefficient is $13/5$.

Otherwise there is a unique tag $i$ with $q_i\ge\alpha$. Keep
only the mass in that child. Put $U,W$ for the masses before and
after $i$, $R$ for the child balance in the current coordinates
(zero when skipped), and $D'=\mathbb E\|R\|_1$. Let $I$ be its
keep event, $C_a=\mathbb E[\mathbf1_I\|T'\|_1]$ and
$C_b=C'-C_a$. Each outside unit creates at least $c_0$ deficit
in coordinate $i$. On a skip this holds for the entire node, and
$U$ is independent of the skip. Accordingly
$$
 \mathbb E U\le C_b/(2t_0 c_0),\qquad
 \mathbb E[\mathbf1_I U]\le p C_b/(2 t_0 c_0).
$$
Pathwise $c_0 W\le(\|T'\|_1+\|R\|_1)/2$ since before-child
mass has nonpositive drift in $i$. In particular
$c_0\mathbb E[\mathbf1_I W]\le(C_a+D')/2$.

Through the end of child $i$ its vector $R$ is fixed. Each coordinate
is absent from all later pure children with conditional probability
at least $t_0$. For $j\le i$ this is automatic, and otherwise the
later skip suffices. On $I$, sum the negative parts of $R$ over
these absent coordinates. They can be reduced by at most $U$ from
before the child and $\eta W$ from later perturbations, since
forecasts only subtract nonnegative components. The remaining
negative mass is at most $\|T'\|_1/2$. Taking expectations gives
$$
 t_0D'/2\le C_a/2+\mathbb E[\mathbf1_I U]+\eta\mathbb E[\mathbf1_I W].
$$
Substituting and multiplying by $2c_0$ yields
$$
 (t_0 c_0-\eta)D'\le\alpha C_a+(p/t_0)C_b=\alpha C',
 \qquad D'\le(64/27)C'.                                             \tag{25}
$$
Here $t_0 c_0-\eta=81/320$ and $p/t_0=\alpha$.
Adding the bounds for $U$ and $W$ shows the discarded mass is at most
$[1/(2t_0 c_0)+(1+64/27)/(2c_0)]C'<5C'$ in expectation.

Inside the tagged child set $z=(q-(1-\eta)e_i)/\eta$ and
$q'=z_+/\|z_+\|_1$. This is defined since $\sum z_j=1$.
For any simplex vector $r$, replacing negative coordinates of $z$
by zero reduces its distance to $r$ by their total magnitude.
Normalizing the positive part costs exactly that same amount in
$\ell_1$. Hence $\|q'-r\|_1\le\|z-r\|_1$. Apply this to the
mass-weighted average of child means, or use zero cost when there
is no mass. The normalized child norm is at most $\|R\|_1/\eta$.
The expected forwarded norm is at most
$(2560/81)C'<B C'$ by (25). This comparison uses the child
balance in the parent coordinates before normalization.

### 9.3. From spatial costs to the game

Use actual means $(r/2,1/2)$ for the composed spatial vector $r$.
Each retained leaf receives $L=B^{2s}$ rounds. Pad with one independent
uniform spatial vertex in this embedding. At an actual price $q$,
represent its spatial part by $\bar q=q_{1:A}/(1-q_K)$ when
$q_K<1$, using any simplex point otherwise. Half the full normalized
spatial ledger equals the actual first $A$ mean balances plus $\bar q$
times the last mean balance. This follows by expanding one increment,
including at $q_K=1$. The expected sum of full normalized norms is
therefore at most $2C$. Every negative active component persists
under padding unless its coordinate was chosen, which happens
independently with probability $1/A$. Doubling the surviving
negative mass shows that the sum of expected active root norms
is at most $2C/(1-1/A)\le4C$.

Tags depend only on the price and preceding indices. Their sets at
distinct leaves are disjoint, and an omitted child carries zero mass.
The conditional node inequalities can therefore be summed and
iterated. Total missing expected mass is at most
$$
             4\cdot260 C\sum_{j=0}^{s-1}B^j\le34 C B^s.
$$
If it exceeds $ML/16$ this gives $C\ge M B^s/544$.
Otherwise use the centered-noise calculation of Section 3.2 on
the disjoint leaf sets and the last coordinate. Parameter $1/2$
also satisfies both variance inequalities there. Its absolute
drift is at most $C$ in expectation, giving $C\ge M\sqrt L/32$.


For any fixed $A\ge3$ one can already use
$s=\lfloor\log T/\log(bB^2)\rfloor$ and $N=\lfloor b^s\rfloor$
for all sufficiently large $T$. The budget fits since
$N B^{2s}\le T$. Here $N\ge b^s/2$, so we get
$C\ge(bB)^s/(8704A_0)$, which is at least a fixed positive
multiple of $T^{\log(bB)/\log(bB^2)}$ because the floor loses
at most a factor $bB$.

For $A\ge86$ we can make the constant uniform.
For $T\ge B^4$ take $s=\lceil\log T/\log(b B^2)\rceil$ and
$N=\lfloor T/B^{2s}\rfloor\le b^s$. For $s\le2$ we have
$B^{2s}\le T$. For $s\ge3$ we have
$T>(b B^2)^{s-1}\ge B^{3s-3}\ge B^{2s}$ because $b\ge B$.
Thus $N\ge T/(2 B^{2s})$, and the budget fits by definition.
In particular
$$
 C\ge\frac{T}{8704 A_0 B^s}
   \ge \frac{T^{\omega(A)}}{8704 A_0 B},\qquad
 \omega(A)=\frac{\log_2 b+5}{\log_2 b+10}.                           \tag{26}
$$
Here $A_0=1+(1-p)/(b-1)\le51/50$ since $b\ge129/4$.
Consequently $2^{-20}$ works as a uniform constant because
$8704(51/50)B<2^{20}$. For $T<B^4=2^{20}$ the last-round
argument in Section 3.3 gives the same lower bound.

For a rational rate set $j=\lfloor\log_2(3A)\rfloor$ and
$d'=j+3A/2^j-4$. On $[1,2]$ the function $\log_2 x$ is above
the chord $x-1$ by its negative second derivative. Applying this
to $3A/2^j$ gives $\log_2 b\ge d'$. Thus
$(d'+5)/(d'+10)$ is a rational lower power. It is above $2/3$
exactly when $d'>5$, first at $A=86$ since $3\cdot85<256<3\cdot86$.
For the prior vertex expression let $j_0=\lfloor\log_2 A\rfloor$
and $d_0=j_0+A/2^{j_0}-1$. The piecewise linear interpolation
of $\log_2$ at powers of two increases, so $d'\ge d_0-3$.
For $d_0\ge16$ the difference
$$
 \frac{d_0+2}{d_0+7}-\frac{d_0+12}{d_0+26}
    =\frac{9d_0-32}{(d_0+7)(d_0+26)}>0
$$
proves improvement throughout the earlier large-dimension branch.
For $4\le K\le65536$ the earlier coordinate power is strictly below
$2/3$. In fact, writing $n'=3^{K-2}$, the difference
$2/3-(2n'-1)/(3n'-1)$ is $1/[3(3n'-1)]$.
Together with (23), this gives strict improvement at every fixed
number of labels covered by the comparison.

## 10. What the word calculation can certify

The following upper bounds are on the rate formula (9) with the
stated choices of parameters. They quantify the use of horizontal
returns. They leave other ways of proving game lower bounds open.

### 10.1. A scalar counting inequality

Any finite horizontal word on $n$ ranks with mean $\mu$ and both
strict guards at least $\rho$ satisfies
$$
                         \mu\rho^2\le\sqrt n.                       \tag{27}
$$
We give a discrete excursion proof. In an auxiliary calculation let
$X_1,\ldots,X_{n-1}$ be independent integers with probability
$2^{-|i|}/3$ at $i$. The mass sums to one, the mean is zero,
$c=\mathbb E(X_j)_+=2/3$ and $\mathbb E X_j^2=4$, by differentiating
the geometric series once and twice at $1/2$. Use heights
$w+S_i$ at ranks $i$, with $S_i=\sum_{j<i}X_j$ and $w$ ranging
over all integers. Counts below sum over $w$ and average over
increments. All counts are nonnegative or differences of finite
nonnegative sums. Rearrangements of nonnegative sums follow by taking
the supremum over finite partial sums.

For $n\ge3$ use a threshold at each interior rank, initially infinite.
A positive height at least its finite threshold is a block. A run is
a maximal consecutive string of positive heights, completed if it
has nonpositive neighbors at both ends. Let $P$ be $(n-2)c$ minus
the count of completed runs without a block. Each interior rank starts
a run for $(X_{i-1})_+$ shifts and ends one for $(-X_i)_+$ shifts.
Initially a counted interior start fails to give a completed run
only if its run continues to the right boundary. This can happen
at most once per shift, and then both a positive and a nonpositive
height occur. Thus
$$
 0\le P_0\le\mathbb E(\max_i S_i-\min_i S_i)\le8\sqrt n.
$$
Indeed stop at the first absolute value at least $y>0$ or the last
rank. Conditional expected squared increases are four before stopping
and zero afterwards, so the hitting probability is at most $4n/y^2$.
Integrating the smaller of one and this bound, splitting at $2\sqrt n$,
gives $4\sqrt n$ for the expected maximum absolute value. The tail
integral identity follows by writing each nonnegative value as the
length below it, or by summing unit steps of an integer tail.

Give each finite threshold a sign, keeping plus ranks strictly to the
left of minus ranks. A plus rank receives the count of runs with a
preceding nonpositive neighbor in which it is the first block. A minus
rank receives the count with a following nonpositive neighbor in which
it is the last block. Separate the signs by a cut. Count the interior
starts on the left and interior ends on the right. Each plus uses a
different such start and each minus a different such end. Each completed
unblocked run uses at least one of the remaining resources since its
start cannot be to the right of its end. Total expected supply is
$(n-2)c$, proving that the sum received is at most $P$.

At a free interior rank $i$ and a positive integer height $y$, the
shift is uniquely $w=y-S_i$. Moving left, let $f_y$ be the probability
to hit a nonpositive height before leaving the alphabet or meeting a
block. Write $h_y$ for the corresponding right probability. These tests
use disjoint increments, since differences from the current height
use only the increments on the relevant side. For a new threshold $t$
the two possible receipts are $A_t=\sum_{y\ge t}f_y$ and
$B_t=\sum_{y\ge t}h_y$. Both tails are finite by the maximum possible
displacement for given increments, bounded by their sum of magnitudes.
Both start at least at $c$ by immediate hits. The increment in $P$ is
$$
       J_t=\sum_{y\ge t} f_y h_y\le A_tB_t
$$
since both tests hold precisely on a previously completed unblocked
run through the new block. Also $f_{y+1}\ge f_y/2$. Increase the
left-adjacent increment by one to keep all heights to the left
unchanged. This injective map costs a probability factor at most two.
Decreasing the right-adjacent increment by one gives $h_{y+1}\ge h_y/2$.
Hence both tails lose at most a factor two per step.

Traverse the word, erasing old pluses at or above each new rank and
old minuses at or below it before inserting. An erasure only decreases
$P$. Given the entry, let $u,v$ be the conditional chances of a
**nonempty** strictly higher, respectively lower, suffix and $d$ the
chance of stopping here. Set $x=uv$. For $x=0$ skip insertion.
Otherwise the rank is interior and free. Choose the first integer
$t\ge1$ with $\sqrt{A_tB_t}\le\sqrt{x}$. This exists by the finite
tails. Since $\sqrt{x}\le1/2<c$, the lower ratio bound gives
$\sqrt{A_tB_t}>\sqrt{x}/2$. Use the sign of the next displacement,
removing the threshold for a tie or stop. This choice labels only the
auxiliary account and is known by the next entry. It keeps the signs
separated.

A surviving plus sees all later ranks strictly higher. Every threshold
to its left at insertion is a plus and persists unchanged, and none
can be added on that side. Its first-block receipt is therefore frozen.
For a surviving minus the same reasoning freezes its right side.
The conditional expected terminal receipt is $uA_t+vB_t$, at least
$2\sqrt{xA_tB_t}$. Its excess over the insertion cost $J_t$ is at
least $\sqrt{xA_tB_t}>x/2$. Summing the terminal receipts and using
the cut bound gives $\mathbb E\sum x\le 2P_0$. The full guard product
$(u+d)(v+d)$ exceeds $x$ by at most $d$ since $u+v+d\le1$.
Expected total stopping probability is at most one by counting last
entries. Hence $\mu\rho^2\le1+16\sqrt n$. For $n\le2$ the same bound
holds because $x$ always vanishes. Substitute independent copies
lexicographically to depth $k$. The mean becomes $\mu^k$ and the
guard is at least $\rho^k$, by the ancestor argument in Section 4.1.
Taking $k$-th roots of $1+16\sqrt{n^k}\le17\sqrt{n^k}$ and letting
$k$ grow proves (27).

### 10.2. The value of retaining returns

Write $E=\log_2(1/\delta)$, $A=\log_2\mu$, $R=\log_2 n$,
$S=\log_2(1/\tau)$ for the ternary formula. Since $H\ge\mu$,
if the numerator in (9) is positive then
$G\le(1+u)/(2+u)$ with $u=(A-2S)/E$. A nonpositive numerator
already gives every upper bound below. By (27) and the horizontal
part of the scale rule, $A\le R/2+2(E-R)$ and hence
$$
                  A\le4E/5+3(A-R)/5 .                               \tag{28}
$$
Without horizontal returns $A\le R$, giving $G\le9/14$, even if the
noise coordinate costs nothing. This comparison applies to (9) with
any vertical word and with no horizontal returns.

Now allow arbitrary horizontal returns but use the vertical products
of Section 7 with the specified $P,\tau$. Write $W,D',S$ for the
total visit bits, total digits and total zeros over the product.
Then $E\ge D'+W$ and $A-R\le W$, since $\mu\le nm\le n2^W$.
Take $x=12/155$. We have $x^{13}>2^{-48}$ and $(1+x)^{65}<2^7$
by integer powers. For every constituent code,
$2^w x^{k_0}\le\binom{d}{k_0}x^{k_0}\le(1+x)^d$ by the binomial
expansion. Taking base-two logs and adding gives
$65W-240S<7D'$ for a nonempty product. Combining with (28) gives
$$
 A-2S\le 4E/5+3W/5-2S
     <4E/5+7(D'+W)/120\le(103/120)E .
$$
For an empty vertical product the no-return case applies. Thus the
limiting power obtained **from this formula with these codes** is at
most $223/343$. This ceiling exceeds $13/20$ by $1/6860$, so it
leaves that target unresolved. The inequality uses the specified guard
cost of the stated construction, without an assumption that those
guards are optimal.

### 10.3. A stricter ceiling for the particular constant-tilt hardware

This is an upper bound on **what the certified rate formula outputs**,
not on the game or on the actual performance of a word if its horizontal
rates can be proved better by other arguments. Consider just the parameter
pairs $a=3/2-\theta^2 k$, $r=1/2-(\theta-1/2)k$ with $a>1$, $r\ge0$
and $k\ge1/(2+\theta^2)$. In particular this necessary inequality follows
for the constant tilts $1/2\le\theta\le1$ directly from (16),(17) and
$F(u)\le1+\theta^2/2$. The algebra below also covers any pairs satisfying
these conditions and their horizontal convex mixtures. Vertical codes use
the stated Section 7 binary signed products with their stated guard costs;
the balance budget need not be exactly attained.

Normalize logs by $\log_2 n$. Let $E$ be the limiting cost of $1/\delta$,
$W,D,S$ the total (normalized) visit bits, binary digits and zero digits
in the vertical product; negligible additive constants are suppressed by
passing to convergent subsequences. Equivalently the inequalities are
homogeneous and can be used with a vanishing tolerance in each finite
budget. We have $E\ge1+r$, $E\ge D+W$, $W\ge a-1$ since $nm\ge\mu$.
For a possibly smaller guaranteed count the inequality $W\ge a-1$
still follows whenever the words cover all $m$ occurrences. For $x=1/24$,
$2^w x^{k_0}\le(1+x)^d$ by the binomial theorem. Put
$b=59/1000$, $h=917/200$; $25^{1000}<24^{1000}2^{59}$ and
$24^{200}<2^{917}$ prove the required log upper bounds. Summing gives
$W\le bD+hS$. In particular $2S\ge A W-BE$ with
$A=2(1+b)/h=2118/4585$, $B=2b/h=118/4585$.
Thus $u_*=(a-2S)/E\le B+[(1-A)a+A]/(1+r)$; the numerator on the
right is positive. A cap $H$ above the mean cannot improve the rate
compared to taking the same exponent for both, when its numerator is positive.

At fixed $\theta$ the last quotient decreases in $k$: its derivative's
numerator is $-P\theta^2+J\theta-J/2$ with
$P=3(1-A)/2$, $J=(3-A)/2$ and $2PJ>J^2$. It suffices to insert
$k=1/(2+\theta^2)$. The quotient becomes
$$
 {3-A+(1+A)\theta^2/2\over7/2-\theta+3\theta^2/2}.
$$
Take $g_0=811/1250$ and $v_0=(2g_0-1)/(1-g_0)-B$. Subtracting
the numerator from $v_0$ times the positive denominator gives the
quadratic $a_0\theta^2-v_0\theta+c_0$, with $a_0=(3v_0-1-A)/2>0$
and $c_0=7v_0/2-3+A$. Its strict discriminant margin is
$4a_0c_0-v_0^2=9373794156/4051424224225>0$. Thus each pair gives
a rate strictly below $811/1250=0.6488$. The quotient at the minimizing
$k$ is continuous and has a strictly smaller limit at infinite $|\theta|$
as $a_0>0$; hence this gap can be taken uniform over admissible pairs.
The underlying inequality $(1-A)a+A<v_0(1+r)$ is affine in $(a,r)$,
so convex mixing of these pairs, even with the Section 8 pair $(2,1)$
which satisfies it as well, cannot reach $g_0$. An unbounded $E$ for
a fixed horizontal pair gives $u_*\le a/E\to0$ directly.
The broader $223/343$ ceiling in Section 10.2 is compatible with this
stricter obstruction. The obstruction does not apply to other vertical
seeds, improved horizontal rate formulas, or a different repair proof.

## 11. Scope and reproducibility

The comparison is with specified lower powers. No optimality or
historical priority follows from the comparison. All probability
laws used to force a score are oblivious. The auxiliary measure
in Section 5 is used in a counting inequality and is never given
access to the forecaster. Prices need no grid. The two limits used
in forming a lower power have a fixed order. Choose finite words
for the desired strict power, then use growing recursion depth
as the horizon increases. There is no proposed practical crossover
horizon for these words.

The companion program checks the rational rates, the endpoint
comparisons, polynomial inequalities and finite examples of the
recurrences and conditional events. The all-length arguments are
the mathematical ones above.
