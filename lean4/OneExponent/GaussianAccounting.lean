import OneExponent.MainEquivalence
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
namespace OneExponent
namespace Gaussian
open Real Finset Filter Topology
open scoped Classical
def sG_hi : ℝ := 442061 / 1000000

theorem growth_hi : g_of_s_real sG_hi < 59051/100000 := by norm_num [sG_hi, g_of_s_real]
theorem decimal_lt : (59051:ℝ)/100000 < 3/5 := by norm_num
theorem growth_hi_three : g_of_s_real sG_hi < 3/5 := growth_hi.trans decimal_lt

theorem cos_hi : cos (π*sG_hi) < sG_hi/(2+sG_hi) := by
  let a : ℝ := 60673585609/1000000000000
  have hm : sin (π/2-π*sG_hi) ≤ sin (3*a) := by
    apply strictMonoOn_sin.monotoneOn
    · constructor <;> dsimp [sG_hi] <;> linarith [pi_pos]
    · constructor <;> dsimp [a] <;> linarith [pi_gt_three]
    · dsimp [sG_hi, a]; linarith [pi_lt_d6]
  have hb := abs_le.mp (sin_bound (x:=a) (by rw [abs_of_nonneg (by norm_num [a] : 0 ≤ a)]; norm_num [a]))
  rw [abs_of_nonneg (by norm_num [a] : 0 ≤ a)] at hb
  have hl : (60635653:ℝ)/1000000000 ≤ sin a := by
    dsimp [a] at hb; linarith [hb.1]
  have hu : sin a ≤ (60637066:ℝ)/1000000000 := by
    dsimp [a] at hb; linarith [hb.2]
  have hp := pow_le_pow_left₀ (by norm_num : 0 ≤ (60635653:ℝ)/1000000000) hl 3
  rw [sin_pi_div_two_sub, sin_three_mul] at hm
  norm_num [sG_hi] at *; linarith

theorem arcsin_hi :
    1/2 - arcsin (1-1/(1+sG_hi/2))/π < sG_hi := by
  have h := (lt_arcsin_iff_sin_lt (x:=π/2-π*sG_hi) (y:=sG_hi/(2+sG_hi))
    (by constructor <;> dsimp [sG_hi] <;> linarith [pi_pos])
    (by constructor <;> norm_num [sG_hi])).2 (by simpa [sin_pi_div_two_sub] using cos_hi)
  rw [show 1-1/(1+sG_hi/2) = sG_hi/(2+sG_hi) by norm_num [sG_hi]]
  have hh : 1/2-sG_hi < arcsin (sG_hi/(2+sG_hi))/π := (lt_div_iff₀ pi_pos).2 (by linarith)
  linarith

/-- Strictly decreasing crossing function. -/
def gap (s : ℝ) := cos (π*s)-s/(2+s)
theorem gap_dec : StrictAntiOn gap (Set.Icc 0 (1/2:ℝ)) := by
  intro x hx y hy h
  have hc := strictAntiOn_cos (show π*x ∈ Set.Icc 0 π by
    constructor
    · exact mul_nonneg pi_pos.le hx.1
    · exact mul_le_of_le_one_right pi_pos.le (hx.2.trans (by norm_num)))
    (show π*y ∈ Set.Icc 0 π by
      constructor
      · exact mul_nonneg pi_pos.le hy.1
      · exact mul_le_of_le_one_right pi_pos.le (hy.2.trans (by norm_num)))
    (mul_lt_mul_of_pos_left h pi_pos)
  have hd : x/(2+x) < y/(2+y) := by
    rw [div_lt_div_iff₀ (by linarith [hx.1]) (by linarith [hy.1])]; linarith
  unfold gap; linarith
theorem root_bracket : ∃! s : ℝ, s ∈ Set.Ioo 0 sG_hi ∧ gap s = 0 := by
  have h0 : 0 < gap 0 := by norm_num [gap]
  have h1 : gap sG_hi < 0 := sub_neg.mpr cos_hi
  have hc : ContinuousOn gap (Set.Icc 0 sG_hi) := by
    unfold gap
    apply ContinuousOn.sub (by fun_prop)
    exact continuousOn_id.div (by fun_prop) (fun x hx => by change 2+x ≠ 0; linarith [hx.1])
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc' (by norm_num [sG_hi]) hc ⟨h1.le,h0.le⟩
  refine ⟨s, ⟨⟨lt_of_le_of_ne hs.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hs.2 (by rintro rfl; linarith)⟩,he⟩, ?_⟩
  intro y hy
  exact gap_dec.injOn (⟨hy.1.1.le, hy.1.2.le.trans (by norm_num [sG_hi])⟩)
    (⟨hs.1,hs.2.trans (by norm_num [sG_hi])⟩) (hy.2.trans he.symm)
def sG := Classical.choose root_bracket.exists
theorem sG_spec : sG ∈ Set.Ioo 0 sG_hi ∧ gap sG = 0 := Classical.choose_spec root_bracket.exists
theorem gG_lt : g_of_s_real sG < 59051/100000 :=
  (g_real_strictMono sG_spec.1.1.le (by norm_num [sG_hi, Set.mem_Ici]) sG_spec.1.2).trans growth_hi

variable {n : ℕ}
abbrev Interval (n : ℕ) := Fin n × Fin n
abbrev Threshold (n : ℕ) := Fin n → WithTop ℝ
def inside (r : Interval n) (i : Fin n) := r.1 ≤ i ∧ i ≤ r.2
def leftClosed (r : Interval n) := 0 < r.1.val
def rightClosed (r : Interval n) := r.2.val+1 < n
def IsRun (Y : Fin n → ℝ) (r : Interval n) : Prop :=
  r.1 ≤ r.2 ∧ (∀ i, inside r i → 0 < Y i) ∧
  (∀ i : Fin n, i.val+1 = r.1.val → Y i ≤ 0) ∧
  (∀ i : Fin n, r.2.val+1 = i.val → Y i ≤ 0)
def runs (Y : Fin n → ℝ) := Finset.univ.filter (IsRun Y)
def blocks (Y : Fin n → ℝ) (t : Threshold n) (i : Fin n) := t i ≤ (Y i : WithTop ℝ)
def clear (Y : Fin n → ℝ) (t : Threshold n) (r : Interval n) :=
  ∀ i, inside r i → ¬blocks Y t i
def complete (r : Interval n) := leftClosed r ∧ rightClosed r
def cnt (Y : Fin n → ℝ) (P : Interval n → Prop) : ℕ := ∑ r ∈ runs Y, if P r then 1 else 0
def C (Y : Fin n → ℝ) (t : Threshold n) := cnt Y (fun r => complete r ∧ clear Y t r)
def plusBill (Y : Fin n → ℝ) (t : Threshold n) (sg : Fin n → Bool) (r : Interval n) :=
  leftClosed r ∧ ∃ i, inside r i ∧ blocks Y t i ∧ sg i = true ∧
    ∀ j, inside r j → j < i → ¬ blocks Y t j
def minusBill (Y : Fin n → ℝ) (t : Threshold n) (sg : Fin n → Bool) (r : Interval n) :=
  rightClosed r ∧ ∃ i, inside r i ∧ blocks Y t i ∧ sg i = false ∧
    ∀ j, inside r j → i < j → ¬ blocks Y t j
/-- Zero-based boundary: columns < k on left, ≥ k on right. -/
def separates (t : Threshold n) (sg : Fin n → Bool) (k : ℕ) :=
  ∀ i, t i ≠ ⊤ → (sg i = true → i.val < k) ∧ (sg i = false → k ≤ i.val)
def startsLeft (k : ℕ) (r : Interval n) := leftClosed r ∧ r.1.val < k
def endsRight (k : ℕ) (r : Interval n) := rightClosed r ∧ k ≤ r.2.val

theorem pointwise_cut (Y : Fin n → ℝ) (t : Threshold n) (sg : Fin n → Bool) (k : ℕ)
    (hs : separates t sg k) :
    C Y t + cnt Y (plusBill Y t sg) + cnt Y (minusBill Y t sg) ≤
      cnt Y (startsLeft k) + cnt Y (endsRight k) := by
  unfold C cnt
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r hr
  have hrun := (Finset.mem_filter.mp hr).2.1
  have pt : plusBill Y t sg r → startsLeft k r := by
    rintro ⟨hl,i,hi,hb,hsign,_⟩
    have hne : t i ≠ ⊤ := by intro h; simp [blocks,h] at hb
    exact ⟨hl,lt_of_le_of_lt hi.1 ((hs i hne).1 hsign)⟩
  have mt : minusBill Y t sg r → endsRight k r := by
    rintro ⟨hl,i,hi,hb,hsign,_⟩
    have hne : t i ≠ ⊤ := by intro h; simp [blocks,h] at hb
    exact ⟨hl,le_trans ((hs i hne).2 hsign) hi.2⟩
  have np : clear Y t r → ¬plusBill Y t sg r := by
    rintro h ⟨_,i,hi,hb,_⟩; exact h i hi hb
  have nm : clear Y t r → ¬minusBill Y t sg r := by
    rintro h ⟨_,i,hi,hb,_⟩; exact h i hi hb
  have cp : complete r → startsLeft k r ∨ endsRight k r := by
    intro h; by_cases hk : r.1.val < k
    · exact Or.inl ⟨h.1,hk⟩
    · exact Or.inr ⟨h.2, le_trans (Nat.le_of_not_gt hk) hrun⟩
  dsimp only
  have ind {a b : Prop} [Decidable a] [Decidable b] (h : a → b) :
      (if a then 1 else 0 : ℕ) ≤ (if b then 1 else 0) := by split_ifs <;> first | omega | tauto
  by_cases h : complete r ∧ clear Y t r
  · simp only [if_pos h,if_neg (np h.2),if_neg (nm h.2),add_zero]
    rcases cp h.1 with l|b
    · simp [l]
    · simp [b]
  · simp only [if_neg h,zero_add]
    exact add_le_add (ind pt) (ind mt)

def erase (t : Threshold n) (i : Fin n) : Threshold n := Function.update t i ⊤
theorem erase_increases_C (Y : Fin n → ℝ) (t : Threshold n) (i : Fin n) :
    C Y t ≤ C Y (erase t i) := by
  apply Finset.sum_le_sum
  intro r _
  have h : clear Y t r → clear Y (erase t i) r := by
    intro h j hj
    by_cases e : j=i
    · subst j; simp [blocks,erase]
    · simpa [blocks,erase,e] using h j hj
  split_ifs <;> first | omega | tauto
/-- Events on the two closed half-segments of the run through i. The run
maximality condition supplies the first nonpositive neighbor on either side. -/
def EL (Y : Fin n → ℝ) (t : Threshold n) (r : Interval n) (i : Fin n) :=
  leftClosed r ∧ ∀ j, inside r j → j ≤ i → ¬blocks Y t j
def ER (Y : Fin n → ℝ) (t : Threshold n) (r : Interval n) (i : Fin n) :=
  rightClosed r ∧ ∀ j, inside r j → i ≤ j → ¬blocks Y t j
theorem insertion_exact (Y : Fin n → ℝ) (t : Threshold n) (i : Fin n) (a : ℝ)
    (hf : t i = ⊤) :
    C Y (Function.update t i (a : WithTop ℝ)) +
      cnt Y (fun r => inside r i ∧ a ≤ Y i ∧ EL Y t r i ∧ ER Y t r i) = C Y t := by
  unfold C cnt
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have event : (EL Y t r i ∧ ER Y t r i) ↔ (complete r ∧ clear Y t r) := by
    constructor
    · rintro ⟨l,b⟩
      exact ⟨⟨l.1,b.1⟩,fun j hj => (le_total j i).elim (l.2 j hj) (b.2 j hj)⟩
    · rintro ⟨h,c⟩; exact ⟨⟨h.1,fun j hj _ => c j hj⟩,⟨h.2,fun j hj _ => c j hj⟩⟩
  have upd : clear Y (Function.update t i (a : WithTop ℝ)) r ↔
      clear Y t r ∧ ¬(inside r i ∧ a ≤ Y i) := by
    constructor
    · intro h
      constructor
      · intro j hj; by_cases e : j=i
        · simp [blocks,e,hf]
        · simpa [blocks,e] using h j hj
      · rintro ⟨hi,ha⟩
        exact h i hi (by simpa [blocks] using ha)
    · rintro ⟨h,hn⟩ j hj; by_cases e : j=i
      · subst j; simpa [blocks] using fun ha => hn ⟨hj,ha⟩
      · simpa [blocks,e] using h j hj
  dsimp only
  rw [upd,event]
  split_ifs <;> first | rfl | tauto

/-- Local primitives only: no Word, score, pressure, or accumulated tree
inequality occurs in this interface. States may have one pending insertion.
Both possible bills of that insertion are stored; 'waive' omits them on an
empty suffix. Trimming resolves its sign and retires all invalid labels. -/
structure AuxiliaryPathLaw (n : ℕ) where
  State : Type
  empty : State
  c : ℝ
  C₀ : ℝ
  p : ℝ
  hc : 0 < c
  hC₀ : 0 ≤ C₀
  hp : 1/2 < p
  hp1 : p ≤ 1
  P : State → ℝ
  left : State → Fin n → ℝ
  right : State → Fin n → ℝ
  waive : State → ℝ
  empty_left : ∀ j, left empty j = 0
  empty_right : ∀ j, right empty j = 0
  empty_waive : waive empty = 0
  terminal : ∀ z, (∑ j, (left z j + right z j)) - waive z ≤ P z
  trim : State → Fin n → State
  trim_P : ∀ z i, P (trim z i) ≤ P z
  trim_left : ∀ z i j, left (trim z i) j = if j < i then left z j else 0
  trim_right : ∀ z i j, right (trim z i) j = if i < j then right z j else 0
  trim_waive : ∀ z i, waive (trim z i) = 0
  A : State → Fin n → ℝ → ℝ
  B : State → Fin n → ℝ → ℝ
  J : State → Fin n → ℝ → ℝ
  put : State → Fin n → ℝ → State
  put_left : ∀ z i t j, left (put z i t) j = left (trim z i) j + if j=i then A z i t else 0
  put_right : ∀ z i t j, right (put z i t) j = right (trim z i) j + if j=i then B z i t else 0
  put_waive : ∀ z i t, waive (put z i t) = A z i t + B z i t
  put_P : ∀ z i t, P (put z i t) = P (trim z i) + J z i t
  Apos : ∀ z i t, 0 ≤ A z i t
  Bpos : ∀ z i t, 0 ≤ B z i t
  start : ∀ z i, 0 < i.val → i.val+1 < n → c^2 ≤ A z i 0 * B z i 0
  cont : ∀ z i, ContinuousOn (fun t => A z i t * B z i t) (Set.Ici 0)
  vanish : ∀ z i, Tendsto (fun t => A z i t * B z i t) atTop (𝓝 0)
  estimate : ∀ z i t, 0 ≤ t → J z i t ≤ C₀ * (A z i t * B z i t)^p

def AuxiliaryPathLaw.P₀ (L : AuxiliaryPathLaw n) := L.P L.empty
def critical (p : ℝ) := p/(2*p-1)
theorem one_le_critical {p : ℝ} (h : 1/2 < p) (hp : p ≤ 1) : 1 ≤ critical p := by
  rw [critical,le_div_iff₀ (by linarith)]; linarith

def emptyMass (w : Word n) := surv (fun _ => False) w
def uMass (i : Fin n) (w : Word n) := up i w - emptyMass w
def vMass (i : Fin n) (w : Word n) := down i w - emptyMass w
def crossMass (i : Fin n) (w : Word n) := uMass i w * vMass i w
theorem empty_le_surv (f : Fin n → Prop) (w : Word n) : emptyMass w ≤ surv f w := by
  induction w with
  | stop => exact le_rfl
  | emit i w ih => simp [emptyMass,surv]; split <;> simp [(surv_bounds f w).1]
  | mix p a b ia ib =>
    exact add_le_add (mul_le_mul_of_nonneg_left ia (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left ib p.property.1)
theorem mass_disjoint (i : Fin n) (w : Word n) : up i w + down i w ≤ 1 + emptyMass w := by
  induction w with
  | stop => norm_num [up,down,emptyMass,surv]
  | emit j w ih =>
    simp [up,down,emptyMass,surv]; split_ifs <;> first | linarith [(surv_bounds (fun k => i < k) w).2, (surv_bounds (fun k => k < i) w).2] | omega
  | mix p a b ha hb =>
    have h := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left hb p.property.1)
    simp only [up,down,emptyMass,surv] at *; linarith
theorem mass_bounds (i : Fin n) (w : Word n) :
    0 ≤ uMass i w ∧ 0 ≤ vMass i w ∧ crossMass i w ≤ 1 ∧
    crossMass i w ≤ product i w ∧ product i w ≤ crossMass i w + emptyMass w := by
  have hu := empty_le_surv (fun j => i < j) w
  have hv := empty_le_surv (fun j => j < i) w
  have hd := (surv_bounds (fun _ : Fin n => False) w).1
  change emptyMass w ≤ up i w at hu
  change emptyMass w ≤ down i w at hv
  change 0 ≤ emptyMass w at hd
  have hP := product_bounds i w
  have h := mass_disjoint i w
  unfold crossMass uMass vMass product at *
  have hle := mul_le_mul (show up i w-emptyMass w ≤ up i w by linarith)
    (show down i w-emptyMass w ≤ down i w by linarith) (sub_nonneg.mpr hv) (hd.trans hu)
  exact ⟨sub_nonneg.mpr hu,sub_nonneg.mpr hv,hle.trans hP.2,hle,by nlinarith [mul_le_mul_of_nonneg_left h hd]⟩
theorem cross_interior {i : Fin n} {w : Word n} (hx : 0 < crossMass i w) :
    0 < i.val ∧ i.val+1 < n := by
  constructor
  · by_contra! h
    have e : (fun j : Fin n => j < i) = (fun _ => False) := by
      funext j; apply propext; simp; change i.val ≤ j.val; omega
    simp [crossMass,vMass,down,e,emptyMass] at hx
  · by_contra! h
    have e : (fun j : Fin n => i < j) = (fun _ => False) := by
      funext j; apply propext; simp; change j.val ≤ i.val; omega
    simp [crossMass,uMass,up,e,emptyMass] at hx

/-- Bernoulli's inequality rescaled to [0,1]: q is the Lipschitz constant. -/
theorem power_increment {x y q : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (hq : 1 ≤ q) :
    y^q ≤ x^q + q*(y-x) := by
  rcases (hx.trans hxy).eq_or_lt with h|h
  · have e : x=0 := by linarith
    simp [←h,e,Real.zero_rpow (by linarith : q ≠ 0)]
  have hr := one_add_mul_self_le_rpow_one_add (s:=x/y-1)
    (by linarith [div_nonneg hx h.le]) hq
  rw [show 1+(x/y-1)=x/y by ring, Real.div_rpow hx h.le] at hr
  have hb := (le_div_iff₀ (rpow_pos_of_pos h q)).mp hr
  have ht : y^q ≤ y := by simpa using Real.rpow_le_rpow_of_exponent_ge' h.le hy (by norm_num : (0:ℝ) ≤ 1) hq
  have hm := mul_le_mul_of_nonneg_left ht (show 0 ≤ q*(1-x/y) by
    apply mul_nonneg (by linarith); exact sub_nonneg.mpr ((div_le_one h).2 hxy))
  have hyc : x/y*y = x := div_mul_cancel₀ _ h.ne'
  nlinarith
def crossCost (Q : ℝ) : Word n → ℝ
  | .stop => 0
  | .emit i w => (crossMass i w)^Q + crossCost Q w
  | .mix p a b => (1-p.val)*crossCost Q a+p.val*crossCost Q b

theorem score_decompose {Q q : ℝ} (hQ : 1 ≤ Q) (hq : Q ≤ q) (w : Word n) :
    Z (2*(q-1)) w ≤ crossCost Q w + q*(1-emptyMass w) := by
  induction w with
  | stop => simp [Z,score,crossCost,emptyMass,surv]
  | mix p a b ha hb =>
    have h := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left hb p.property.1)
    rw [Z_mix,crossCost]; simp only [emptyMass,surv] at *; linarith
  | emit i w ih =>
    obtain ⟨hu,hv,h1,h2,h3⟩ := mass_bounds i w
    have hz : 0 ≤ crossMass i w := mul_nonneg hu hv
    have hh := power_increment hz h2 (product_bounds i w).2 (hQ.trans hq)
    have ht := Real.rpow_le_rpow_of_exponent_ge' hz h1 (show 0 ≤ Q by linarith) hq
    rw [Z_emit,crossCost,show 1+2*(q-1)/2=q by ring]
    simp only [emptyMass,surv,if_false,sub_zero,mul_one] at *
    nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ q by linarith)]

variable (L : AuxiliaryPathLaw n)
def liability (z : L.State) (w : Word n) : ℝ :=
  (∑ j, (L.left z j * up j w + L.right z j * down j w)) - L.waive z * emptyMass w

theorem liability_empty (w : Word n) : liability L L.empty w = 0 := by
  simp [liability,L.empty_left,L.empty_right,L.empty_waive]
theorem liability_stop (z : L.State) : liability L z .stop ≤ L.P z := by
  simpa [liability,up,down,surv,emptyMass] using L.terminal z
theorem liability_trim (z : L.State) (i : Fin n) (w : Word n) :
    liability L z (.emit i w) = liability L (L.trim z i) w := by
  simp only [liability,L.trim_left,L.trim_right,L.trim_waive,emptyMass,up,down,surv,
    if_false,mul_zero,zero_mul,sub_zero]
  apply Finset.sum_congr rfl
  intro j _; split_ifs <;> simp
theorem liability_mix (z : L.State) (v : Price) (a b : Word n) :
    liability L z (.mix v a b) = (1-v.val)*liability L z a + v.val*liability L z b := by
  simp only [liability,up,down,emptyMass,surv,mul_sub,Finset.mul_sum]
  have h (j : Fin n) : L.left z j*((1-v.val)*up j a + v.val*up j b) +
      L.right z j*((1-v.val)*down j a + v.val*down j b) =
      (1-v.val)*(L.left z j*up j a+L.right z j*down j a) +
      v.val*(L.left z j*up j b+L.right z j*down j b) := by ring
  simp only [up,down] at h
  simp only [h,Finset.sum_add_distrib]; ring

theorem liability_put (z : L.State) (i : Fin n) (t : ℝ) (w : Word n) :
    liability L (L.put z i t) w = liability L (L.trim z i) w +
    L.A z i t * uMass i w + L.B z i t * vMass i w := by
  simp only [liability,L.put_left,L.put_right,L.put_waive,L.trim_waive,zero_mul,sub_zero,
    add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    uMass,vMass]
  ring

theorem calibrated_cost {ℓ : ℝ} (hℓ : 0 < ℓ) (hc : ℓ ≤ L.c)
    (hsmall : L.C₀ * ℓ^(2*L.p-1) ≤ 1) (z : L.State) (i : Fin n) (w : Word n)
    (hx : 0 < crossMass i w) :
    ∃ t : ℝ, 0 ≤ t ∧ L.J z i t ≤ ℓ * (crossMass i w)^(critical L.p) ∧
      2*(ℓ*(crossMass i w)^(critical L.p)) ≤
        L.A z i t * uMass i w + L.B z i t * vMass i w := by
  let x := crossMass i w
  let a := 1/(2*L.p-1)
  let T := ℓ^2*x^a
  have hp := L.hp
  have hd : 0 < 2*L.p-1 := by linarith
  have ha : 0 ≤ a := (one_div_pos.mpr hd).le
  obtain ⟨hu,hv,hx1,_,_⟩ := mass_bounds i w
  have hT : 0 < T := mul_pos (pow_pos hℓ _) (rpow_pos_of_pos hx _)
  have hT1 : T ≤ L.c^2 := (mul_le_of_le_one_right (sq_nonneg ℓ)
    (rpow_le_one hx.le hx1 ha)).trans (pow_le_pow_left₀ hℓ.le hc 2)
  obtain ⟨b,hb,hb'⟩ := ((L.vanish z i).eventually (gt_mem_nhds hT)).and
    (eventually_ge_atTop (0:ℝ)) |>.exists
  obtain ⟨hi,hj⟩ := cross_interior hx
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hb' ((L.cont z i).mono
    Set.Icc_subset_Ici_self) ⟨hb.le,hT1.trans (L.start z i hi hj)⟩
  have he1 : a*L.p = critical L.p := by dsimp [a,critical]; ring
  have he2 : 1+a = critical L.p*2 := by dsimp [a,critical]; field_simp; ring
  have he3 : ℓ^(2*L.p) = ℓ^(2*L.p-1)*ℓ := by
    calc
      _ = ℓ^((2*L.p-1)+1) := by congr 1; ring
      _ = _ := by rw [rpow_add hℓ,rpow_one]
  have hcost := L.estimate z i t ht.1
  change L.A z i t * L.B z i t = T at he
  rw [he] at hcost
  change L.J z i t ≤ L.C₀*(ℓ^2*x^a)^L.p at hcost
  rw [mul_rpow (sq_nonneg _) (rpow_nonneg hx.le _),← rpow_natCast_mul hℓ.le,← rpow_mul hx.le] at hcost
  norm_num only [Nat.cast_ofNat] at hcost
  rw [he3,he1] at hcost
  have hpay : (ℓ*x^(critical L.p))^2 =
      (L.A z i t*uMass i w)*(L.B z i t*vMass i w) := by
    calc
      _ = ℓ^2*x^(critical L.p*2) := by dsimp [x]; rw [mul_pow, rpow_mul hx.le]; norm_num
      _ = (ℓ^2*x^a)*x := by rw [←he2,rpow_add hx,rpow_one]; ring
      _ = _ := by change T*x = _; rw [←he]; dsimp [x,crossMass]; ring
  refine ⟨t,ht.1,hcost.trans ?_,?_⟩
  · have m := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hℓ.le (rpow_nonneg hx.le (critical L.p)))
    linarith
  · have hA := mul_nonneg (L.Apos z i t) hu
    have hB := mul_nonneg (L.Bpos z i t) hv
    exact two_mul_le_add_of_sq_eq_mul hA hB hpay

theorem tree_account {ℓ : ℝ} (hℓ : 0 < ℓ) (hc : ℓ ≤ L.c)
    (hsmall : L.C₀*ℓ^(2*L.p-1) ≤ 1) (w : Word n) (z : L.State) :
    ℓ * crossCost (critical L.p) w + liability L z w ≤ L.P z := by
  induction w generalizing z with
  | stop => simpa [crossCost] using liability_stop L z
  | mix v a b ha hb =>
    have h := add_le_add (mul_le_mul_of_nonneg_left (ha z) (sub_nonneg.mpr v.property.2))
      (mul_le_mul_of_nonneg_left (hb z) v.property.1)
    rw [crossCost,liability_mix]; linarith
  | emit i w ih =>
    rw [crossCost,liability_trim]
    by_cases hx : 0 < crossMass i w
    · obtain ⟨t,_,hcost,hpay⟩ := calibrated_cost L hℓ hc hsmall z i w hx
      have H := ih (L.put z i t)
      rw [liability_put,L.put_P] at H
      linarith [L.trim_P z i]
    · obtain ⟨hu,hv,_,_,_⟩ := mass_bounds i w
      have h0 : crossMass i w = 0 := le_antisymm (le_of_not_gt hx) (mul_nonneg hu hv)
      rw [h0,zero_rpow (by linarith [one_le_critical L.hp L.hp1] : critical L.p ≠ 0),zero_add]
      exact (ih _).trans (L.trim_P z i)

theorem word_bound {ℓ q : ℝ} (hℓ : 0 < ℓ) (hc : ℓ ≤ L.c)
    (hsmall : L.C₀*ℓ^(2*L.p-1) ≤ 1) (hq : critical L.p ≤ q) (w : Word n) :
    Z (2*(q-1)) w ≤ q + L.P₀/ℓ := by
  have hQ := one_le_critical L.hp L.hp1
  have H := tree_account L hℓ hc hsmall w L.empty
  rw [liability_empty,add_zero,mul_comm] at H
  have h := (le_div_iff₀ hℓ).2 H
  change crossCost (critical L.p) w ≤ L.P₀/ℓ at h
  have h0 : 0 ≤ emptyMass w := (surv_bounds _ w).1
  nlinarith [score_decompose hQ hq w,mul_nonneg (show 0 ≤ q by linarith) h0]

theorem pressure_bound {ℓ q : ℝ} (hℓ : 0 < ℓ) (hc : ℓ ≤ L.c)
    (hsmall : L.C₀*ℓ^(2*L.p-1) ≤ 1) (hq : critical L.p ≤ q) :
    D (2*(q-1)) n ≤ q+L.P₀/ℓ := ciSup_le (word_bound L hℓ hc hsmall hq)

/-- Tensor removal. rate_limit already uses D_power and D_supermultiplicative.
No uniformity in H is used; all constants here are fixed before the limit. -/
theorem tensor_remove {s H q K : ℝ} (hs : 0 ≤ s) (hH : 0 ≤ H) (hq : 0 ≤ q) (hK : 0 ≤ K)
    (hb : ∀ n : ℕ, 3 ≤ n → D s n ≤ q+K*(n:ℝ)^H*sqrt (log (2*(n:ℝ)))) :
    ∀ n : ℕ, 2 ≤ n → D s n ≤ (n:ℝ)^H := by
  let k := q+2*K+1
  have hk : 0 < k := by dsimp [k]; linarith
  have htop : Tendsto (fun n : ℕ => log k/log n + H + log (log n)/log n) atTop (𝓝 H) := by
    have ht : Tendsto (fun n : ℕ => log (log n)/log n) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_nat_atTop
    simpa using ((log_constant_zero (log k)).add (tendsto_const_nhds (x:=H))).add ht
  have hle : ∀ᶠ n : ℕ in atTop, rate s n ≤ log k/log n + H + log (log n)/log n := by
    filter_upwards [eventually_ge_atTop 3,log_nat_atTop.eventually (eventually_ge_atTop 1)]
      with n hn hn'
    change 1 ≤ log (n:ℝ) at hn'
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hn2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hnp := zero_lt_one.trans_le hn1
    have hl : 0 < log (n:ℝ) := by linarith
    have hlog := log_le_log (by norm_num : (0:ℝ) < 2) hn2
    have hpn := Real.one_le_rpow hn1 hH
    have hprod : 1 ≤ (n:ℝ)^H*log n := one_le_mul_of_one_le_of_one_le hpn hn'
    have hsqrt : sqrt (log (2*(n:ℝ))) ≤ 2*log n := by
      rw [log_mul (by norm_num : (2:ℝ) ≠ 0) hnp.ne']
      apply (Real.sqrt_le_left (by linarith)).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hn') hl.le]
    have hlarge : D s n ≤ k*(n:ℝ)^H*log n := by
      apply (hb n hn).trans
      have hh := mul_le_mul_of_nonneg_left hsqrt (mul_nonneg hK (zero_le_one.trans hpn))
      have hh' := mul_le_mul_of_nonneg_left hprod hq
      dsimp [k]; nlinarith
    have hlogD := log_le_log (D_pos hs (by omega)) hlarge
    rw [log_mul (mul_pos hk (rpow_pos_of_pos hnp H)).ne' hl.ne',
      log_mul hk.ne' (rpow_pos_of_pos hnp H).ne',log_rpow hnp] at hlogD
    unfold rate
    apply (div_le_iff₀ hl).2
    convert hlogD using 1; field_simp
  have hd : d s ≤ H := le_of_tendsto_of_tendsto (rate_limit hs) htop hle
  intro n hn
  have h := (rate_le_d hs hn).trans hd
  have hn0 : (0:ℝ) < n := by positivity
  rw [rate,div_le_iff₀ (alphabet_log_pos hn)] at h
  apply (log_le_log_iff (D_pos hs (by omega)) (rpow_pos_of_pos hn0 H)).1
  simpa [log_rpow hn0] using h

/-- A common positive calibration scale follows from a lower c and upper C₀. -/
theorem common_scale {p c₁ K : ℝ} (hp : 1/2 < p) (hc : 0 < c₁) (hK : 0 ≤ K) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ≤ c₁ ∧ K*ℓ^(2*p-1) ≤ 1 := by
  let a := 2*p-1
  have ha : 0 < a := by dsimp [a]; linarith
  have hK' : 0 < K+1 := by linarith
  let b := (1/(K+1))^(1/a)
  have hb : 0 < b := rpow_pos_of_pos (one_div_pos.mpr hK') _
  refine ⟨min c₁ b,lt_min hc hb,min_le_left _ _,?_⟩
  have hm := mul_le_mul_of_nonneg_left (rpow_le_rpow (lt_min hc hb).le (min_le_right c₁ b) ha.le) hK
  apply hm.trans
  dsimp [b]; rw [←rpow_mul (one_div_pos.mpr hK').le,one_div_mul_cancel ha.ne',rpow_one]
  rw [mul_one_div,div_le_one hK']; linarith

/-- Only alphabets n≥3 need laws. Their constants, not the states, are uniform. -/
theorem family_power {s H p c₁ C₁ K : ℝ} (hs : 0 ≤ s) (hH : 0 ≤ H) (hp : 1/2 < p)
    (hc : 0 < c₁) (hC : 0 ≤ C₁) (hK : 0 ≤ K) (hq : critical p ≤ 1+s/2)
    (F : ∀ n : ℕ, 3 ≤ n → AuxiliaryPathLaw n)
    (hF : ∀ n hn, (F n hn).p = p ∧ c₁ ≤ (F n hn).c ∧ (F n hn).C₀ ≤ C₁ ∧
      (F n hn).P₀ ≤ K*(n:ℝ)^H*sqrt (log (2*(n:ℝ)))) :
    ∀ n : ℕ, 2 ≤ n → D s n ≤ (n:ℝ)^H := by
  obtain ⟨ℓ,hℓ,hc',hC'⟩ := common_scale hp hc hC
  apply tensor_remove (q:=1+s/2) (K:=K/ℓ) hs hH (by linarith) (div_nonneg hK hℓ.le)
  intro n hn
  obtain ⟨h1,h2,h3,h4⟩ := hF n hn
  have hsmall : (F n hn).C₀*ℓ^(2*(F n hn).p-1) ≤ 1 := by
    rw [h1]; exact (mul_le_mul_of_nonneg_right h3 (rpow_nonneg hℓ.le _)).trans hC'
  have hh := pressure_bound (q:=1+s/2) (F n hn) hℓ (hc'.trans h2) hsmall (by simpa [h1] using hq)
  rw [show 2*(1+s/2-1)=s by ring] at hh
  apply hh.trans
  have hm := div_le_div_of_nonneg_right h4 hℓ.le
  apply add_le_add_left
  convert hm using 1; ring

def εG : ℝ := 1/2-sG_hi
def pG : ℝ := 1/(1+sin (π*εG))
theorem epsilonG_range : εG ∈ Set.Ioo 0 (1/2:ℝ) := by constructor <;> norm_num [εG,sG_hi]
theorem rhoG_lt : sin (π*εG) < sG_hi/(2+sG_hi) := by
  rw [show π*εG = π/2-π*sG_hi by unfold εG; ring,sin_pi_div_two_sub]; exact cos_hi
theorem pG_range : 1/2 < pG ∧ pG ≤ 1 := by
  have r0 : 0 ≤ sin (π*εG) := sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg pi_pos.le epsilonG_range.1.le)
    (mul_le_of_le_one_right pi_pos.le (epsilonG_range.2.le.trans (by norm_num)))
  have r1 : sin (π*εG) < 1 := rhoG_lt.trans (by norm_num [sG_hi])
  have h : 0 < 1+sin (π*εG) := by linarith
  rw [pG,lt_div_iff₀ h,div_le_iff₀ h]; constructor <;> linarith
theorem critical_pG : critical pG < 1+sG_hi/2 := by
  have h1 := pG_range.1
  have hρ := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le epsilonG_range.1.le)
      (mul_le_of_le_one_right pi_pos.le (epsilonG_range.2.le.trans (by norm_num)))
  have hpos : 0 < 1+sin (π*εG) := by linarith
  rw [critical,div_lt_iff₀ (by linarith : 0 < 2*pG-1)]
  dsimp [pG]
  apply (mul_lt_mul_right hpos).mp
  have he : 1/(1+sin (π*εG))*(1+sin (π*εG))=1 := one_div_mul_cancel hpos.ne'
  have hh := rhoG_lt
  rw [mul_assoc,sub_mul,mul_assoc,he,mul_one,one_mul]
  norm_num [sG_hi] at hh ⊢
  linarith

theorem family_pass {c₁ C₁ K : ℝ} (hc : 0 < c₁) (hC : 0 ≤ C₁) (hK : 0 ≤ K)
    (F : ∀ n : ℕ, 3 ≤ n → AuxiliaryPathLaw n)
    (hF : ∀ n hn, (F n hn).p = pG ∧ c₁ ≤ (F n hn).c ∧ (F n hn).C₀ ≤ C₁ ∧
      (F n hn).P₀ ≤ K*(n:ℝ)^(1/2-εG)*sqrt (log (2*(n:ℝ)))) :
    Pass sG_hi := by
  have h := family_power (s:=sG_hi) (H:=1/2-εG) (by norm_num [sG_hi])
    (by norm_num [sG_hi,εG]) pG_range.1 hc hC hK critical_pG.le F hF
  simpa [Pass,εG] using h

theorem star_bound_of_pass (h : Pass sG_hi) : g_of_s_real sStar < 59051/100000 :=
  (g_real_strictMono.monotoneOn star_pos.le (by norm_num [sG_hi,Set.mem_Ici])
    ((pass_iff (by norm_num [sG_hi])).mp h)).trans_lt growth_hi


/-- If a height lies in two maximal positive intervals, they are the same
run. Thus a threshold insertion removes either zero or one run per sample. -/
theorem run_unique_at {Y : Fin n → ℝ} {r b : Interval n} {i : Fin n}
    (hr : IsRun Y r) (hb : IsRun Y b) (hri : inside r i) (hbi : inside b i) : r = b := by
  have left_le {r b : Interval n} (hr : IsRun Y r) (hb : IsRun Y b)
      (hri : inside r i) (hbi : inside b i) : b.1 ≤ r.1 := by
    by_contra! h
    let j : Fin n := ⟨b.1.val-1,by have := b.1.isLt; omega⟩
    have hj : j.val+1=b.1.val := by change b.1.val-1+1=_; have : r.1.val < b.1.val := h; omega
    have insidej : inside r j := by
      obtain ⟨l,u⟩ := hri; obtain ⟨l',u'⟩ := hbi
      change r.1.val ≤ j.val ∧ j.val ≤ r.2.val
      change r.1.val < b.1.val at h; change i.val ≤ r.2.val at u; change b.1.val ≤ i.val at l'; omega
    exact (not_lt_of_ge (hb.2.2.1 j hj)) (hr.2.1 j insidej)
  have right_le {r b : Interval n} (hr : IsRun Y r) (hb : IsRun Y b)
      (hri : inside r i) (hbi : inside b i) : r.2 ≤ b.2 := by
    by_contra! h
    have hx : b.2.val < r.2.val := h
    let j : Fin n := ⟨b.2.val+1,by have := r.2.isLt; omega⟩
    have insidej : inside r j := by
      obtain ⟨l,u⟩ := hri; obtain ⟨l',u'⟩ := hbi
      change r.1.val ≤ b.2.val+1 ∧ b.2.val+1 ≤ r.2.val
      change r.1.val ≤ i.val at l; change i.val ≤ b.2.val at u'; omega
    exact (not_lt_of_ge (hb.2.2.2 j rfl)) (hr.2.1 j insidej)
  exact Prod.ext (le_antisymm (left_le hb hr hbi hri) (left_le hr hb hri hbi))
    (le_antisymm (right_le hr hb hri hbi) (right_le hb hr hbi hri))

def firstAt (Y : Fin n → ℝ) (t : Threshold n) (r : Interval n) (i : Fin n) :=
  leftClosed r ∧ inside r i ∧ blocks Y t i ∧ ∀ j, inside r j → j < i → ¬blocks Y t j
def lastAt (Y : Fin n → ℝ) (t : Threshold n) (r : Interval n) (i : Fin n) :=
  rightClosed r ∧ inside r i ∧ blocks Y t i ∧ ∀ j, inside r j → i < j → ¬blocks Y t j
theorem frozen_left {Y : Fin n → ℝ} {t b : Threshold n} {r : Interval n} {i : Fin n}
    (h : ∀ j, j ≤ i → t j=b j) : firstAt Y t r i ↔ firstAt Y b r i := by
  unfold firstAt blocks
  simp only [h i le_rfl]
  constructor <;> rintro ⟨a,c,d,e⟩ <;> refine ⟨a,c,d,fun j hj hji => ?_⟩
  · rw [←h j hji.le]; exact e j hj hji
  · rw [h j hji.le]; exact e j hj hji
theorem frozen_right {Y : Fin n → ℝ} {t b : Threshold n} {r : Interval n} {i : Fin n}
    (h : ∀ j, i ≤ j → t j=b j) : lastAt Y t r i ↔ lastAt Y b r i := by
  unfold lastAt blocks
  simp only [h i le_rfl]
  constructor <;> rintro ⟨a,c,d,e⟩ <;> refine ⟨a,c,d,fun j hj hij => ?_⟩
  · rw [←h j hij.le]; exact e j hj hij
  · rw [h j hij.le]; exact e j hj hij
theorem new_first {Y : Fin n → ℝ} {t : Threshold n} {r : Interval n} {i : Fin n} {a : ℝ}
    (hf : t i = ⊤) : firstAt Y (Function.update t i (a : WithTop ℝ)) r i ↔
      inside r i ∧ a ≤ Y i ∧ EL Y t r i := by
  unfold firstAt EL
  constructor
  · rintro ⟨l,m,b,e⟩
    refine ⟨m,by simpa [blocks] using b,l,fun j hj hji => ?_⟩
    rcases hji.eq_or_lt with hj'|hj'
    · subst j; simp [blocks,hf]
    · simpa [blocks,hj'.ne] using e j hj hj'
  · rintro ⟨m,b,l,e⟩
    exact ⟨l,m,by simpa [blocks] using b,fun j hj hji => by
      simpa [blocks,hji.ne] using e j hj hji.le⟩
theorem new_last {Y : Fin n → ℝ} {t : Threshold n} {r : Interval n} {i : Fin n} {a : ℝ}
    (hf : t i = ⊤) : lastAt Y (Function.update t i (a : WithTop ℝ)) r i ↔
      inside r i ∧ a ≤ Y i ∧ ER Y t r i := by
  unfold lastAt ER
  constructor
  · rintro ⟨l,m,b,e⟩
    refine ⟨m,by simpa [blocks] using b,l,fun j hj hij => ?_⟩
    rcases hij.eq_or_lt with hj'|hj'
    · subst j; simp [blocks,hf]
    · simpa [blocks,hj'.ne'] using e j hj hj'
  · rintro ⟨m,b,l,e⟩
    exact ⟨l,m,by simpa [blocks] using b,fun j hj hij => by
      simpa [blocks,hij.ne'] using e j hj hij.le⟩

theorem root_unique_on_half {x : ℝ} (hx : x ∈ Set.Icc 0 (1/2:ℝ)) (h : gap x=0) :
    x=sG := gap_dec.injOn hx ⟨sG_spec.1.1.le,sG_spec.1.2.le.trans (by norm_num [sG_hi])⟩
      (h.trans sG_spec.2.symm)

/-- The endpoint pG is unnecessary: the strict rational margin leaves room
for the loss from the Gaussian height-shift argument. -/
theorem delta_slack : ∃ δ : ℝ, δ ∈ Set.Ioo 0 1 ∧
    let p := 1/2+(1-δ)*(pG-1/2)
    1/2 < p ∧ p < pG ∧ critical p < 1+sG_hi/2 := by
  let p (δ : ℝ) := 1/2+(1-δ)*(pG-1/2)
  have h0 : p 0 = pG := by dsimp [p]; ring
  have hpos := pG_range.1
  have hcont : ContinuousAt (fun δ => critical (p δ)) 0 := by
    unfold critical; apply ContinuousAt.div (by dsimp [p]; fun_prop) (by dsimp [p]; fun_prop)
    rw [h0]; linarith
  have hsmall := hcont.eventually (gt_mem_nhds (show critical (p 0) < 1+sG_hi/2 by rw [h0]; exact critical_pG))
  obtain ⟨η,hη,he⟩ := Metric.eventually_nhds_iff.mp hsmall
  let δ := min η 1 / 2
  have hm : 0 < min η 1 := lt_min hη zero_lt_one
  have hδ : 0 < δ := half_pos hm
  have hδ1 : δ < 1 := by dsimp [δ]; linarith [min_le_right η 1]
  have hd : dist δ 0 < η := by rw [Real.dist_eq,sub_zero,abs_of_pos hδ]; dsimp [δ]; linarith [min_le_left η 1]
  exact ⟨δ,⟨hδ,hδ1⟩,by dsimp [p] at *; nlinarith [mul_pos (sub_pos.mpr hδ1) (sub_pos.mpr hpos)],
    by nlinarith [mul_pos hδ (sub_pos.mpr hpos)],he hd⟩

theorem family_pass_slack {p c₁ C₁ K : ℝ} (hp : 1/2 < p) (hq : critical p ≤ 1+sG_hi/2)
    (hc : 0 < c₁) (hC : 0 ≤ C₁) (hK : 0 ≤ K)
    (F : ∀ n : ℕ, 3 ≤ n → AuxiliaryPathLaw n)
    (hF : ∀ n hn, (F n hn).p = p ∧ c₁ ≤ (F n hn).c ∧ (F n hn).C₀ ≤ C₁ ∧
      (F n hn).P₀ ≤ K*(n:ℝ)^(1/2-εG)*sqrt (log (2*(n:ℝ)))) :
    Pass sG_hi := by
  have h := family_power (s:=sG_hi) (H:=1/2-εG) (by norm_num [sG_hi])
    (by norm_num [sG_hi,εG]) hp hc hC hK hq F hF
  simpa [Pass,εG] using h
theorem uniform_word_bound (L : AuxiliaryPathLaw n) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ≤ L.c ∧ L.C₀*ℓ^(2*L.p-1) ≤ 1 ∧
      ∀ q : ℝ, critical L.p ≤ q → ∀ w : Word n, Z (2*(q-1)) w ≤ q+L.P₀/ℓ := by
  obtain ⟨ℓ,h,hc,hs⟩ := common_scale L.hp L.hc L.hC₀
  exact ⟨ℓ,h,hc,hs,fun _ hq => word_bound L h hc hs hq⟩

theorem transfer_consequences (h : Pass sG_hi)
    (upper : ∀ s ∈ Set.Icc (0:ℝ) 1, Pass s → UpperBound s) :
    UpperBound sG_hi ∧ g_of_s_real sStar < 59051/100000 ∧ (59051:ℝ)/100000 < 3/5 :=
  ⟨upper _ (by constructor <;> norm_num [sG_hi]) h,star_bound_of_pass h,decimal_lt⟩
end Gaussian
end OneExponent
