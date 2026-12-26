import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Finite adaptive binary moment trees

An alternative to the KL chain-rule step in §3.4.
This file takes the per-order affinity bound as input. A fixed seed gives
a finite binary tree. Its depth need not be fixed and each action has its
own copy cost. Formal development assisted by OpenAI Codex.
-/

set_option autoImplicit false
namespace AdaptiveBinary
noncomputable section

inductive Tree where
  | stop (estimate : ℝ)
  | measure (order : ℕ) (yes no : Tree)

def cost : Tree → ℕ
  | .stop _ => 0
  | .measure j yes no => j + max (cost yes) (cost no)

def admissible : Tree → Prop
  | .stop _ => True
  | .measure j yes no => 2 ≤ j ∧ admissible yes ∧ admissible no

def risk (p : ℕ → ℝ) (x : ℝ) : Tree → ℝ
  | .stop a => |x-a|
  | .measure j yes no => p j * risk p x yes + (1-p j) * risk p x no

def affinity (p q : ℝ) : ℝ :=
  Real.sqrt p * Real.sqrt q + Real.sqrt (1-p) * Real.sqrt (1-q)

def Valid (p : ℕ → ℝ) : Prop := ∀ j, 2 ≤ j → 0 ≤ p j ∧ p j ≤ 1

theorem affinity_le_one {p q : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) : affinity p q ≤ 1 := by
  unfold affinity
  nlinarith only [Real.sq_sqrt hp, Real.sq_sqrt hq, Real.sq_sqrt (sub_nonneg.mpr hp'),
    Real.sq_sqrt (sub_nonneg.mpr hq'), sq_nonneg (Real.sqrt p - Real.sqrt q),
    sq_nonneg (Real.sqrt (1-p) - Real.sqrt (1-q))]

theorem leaf_bound (u v x y a : ℝ) :
    u*v*|x-y| ≤ u^2*|x-a| + v^2*|y-a| + (u^2+v^2)/4 * |x-y| := by
  have ha := abs_sub_le x a y
  rw [abs_sub_comm a y] at ha
  rcases le_total (u^2) (v^2) with h | h
  · have hh : u*v - (u^2+v^2)/4 ≤ u^2 := by nlinarith [sq_nonneg (2*u-v)]
    nlinarith only [mul_le_mul_of_nonneg_right hh (abs_nonneg (x-y)),
      mul_le_mul_of_nonneg_left ha (sq_nonneg u),
      mul_le_mul_of_nonneg_right h (abs_nonneg (y-a))]
  · have hh : u*v - (u^2+v^2)/4 ≤ v^2 := by nlinarith [sq_nonneg (2*v-u)]
    nlinarith only [mul_le_mul_of_nonneg_right hh (abs_nonneg (x-y)),
      mul_le_mul_of_nonneg_left ha (sq_nonneg v),
      mul_le_mul_of_nonneg_right h (abs_nonneg (x-a))]

/-- Induction on a decision tree with weights u and v proportional to
square roots of the respective probabilities of the current history. -/
theorem tree_bound {p q : ℕ → ℝ} {ε : ℝ}
    (hp : Valid p) (hq : Valid q) (hε : 0 ≤ ε)
    (ha : ∀ j : ℕ, 2 ≤ j → 1 - affinity (p j) (q j) ≤ j * ε)
    (x y : ℝ) (T : Tree) (hT : admissible T) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u*v*(1 - cost T * ε)*|x-y| ≤
      u^2*risk p x T + v^2*risk q y T + (u^2+v^2)/4 * |x-y| := by
  induction T generalizing u v with
  | stop a => simpa [cost, risk] using leaf_bound u v x y a
  | measure j yes no hy hn =>
    obtain ⟨hj, hy', hn'⟩ := hT
    obtain ⟨hp0, hp1⟩ := hp j hj
    obtain ⟨hq0, hq1⟩ := hq j hj
    let m := max (cost yes) (cost no)
    have hAff := affinity_le_one hp0 hp1 hq0 hq1
    have hmain : 1 - (j + (m : ℝ)) * ε ≤
        Real.sqrt (p j) * Real.sqrt (q j) * (1 - cost yes * ε) +
        Real.sqrt (1-p j) * Real.sqrt (1-q j) * (1 - cost no * ε) := by
      have hb : 1 - (j + (m : ℝ))*ε ≤ affinity (p j) (q j) * (1 - m * ε) := by
        nlinarith only [ha j hj,
          mul_le_mul_of_nonneg_right hAff (show 0 ≤ (m : ℝ) * ε by positivity)]
      have hleft : (cost yes : ℝ) ≤ m := by exact_mod_cast le_max_left (cost yes) (cost no)
      have hright : (cost no : ℝ) ≤ m := by exact_mod_cast le_max_right (cost yes) (cost no)
      unfold affinity at hb
      rw [add_mul _ _ (1 - m * ε)] at hb
      refine hb.trans (add_le_add ?_ ?_)
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [mul_le_mul_of_nonneg_right hleft hε]
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [mul_le_mul_of_nonneg_right hright hε]
    have hyes := hy hy' (u*Real.sqrt (p j)) (v*Real.sqrt (q j)) (by positivity) (by positivity)
    have hno := hn hn' (u*Real.sqrt (1-p j)) (v*Real.sqrt (1-q j)) (by positivity) (by positivity)
    simp only [mul_pow, Real.sq_sqrt hp0, Real.sq_sqrt hq0] at hyes
    simp only [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hp1),
      Real.sq_sqrt (sub_nonneg.mpr hq1)] at hno
    simp only [cost, risk, Nat.cast_add]
    have hm := mul_le_mul_of_nonneg_right hmain
      (show 0 ≤ u*v*|x-y| by positivity)
    unfold m at hm
    linarith only [hyes, hno, hm]

/-- Absolute-loss lower bound with stopping and cost-weighted order choice. -/
theorem lower_risk {p q : ℕ → ℝ} {ε : ℝ} {n : ℕ}
    (hp : Valid p) (hq : Valid q) (hε : 0 ≤ ε)
    (ha : ∀ j : ℕ, 2 ≤ j → 1 - affinity (p j) (q j) ≤ j * ε)
    (hb : (n : ℝ) * ε ≤ 1/4) (x y : ℝ) (T : Tree) (hT : admissible T)
    (hc : cost T ≤ n) :
    |x-y|/8 ≤ max (risk p x T) (risk q y T) := by
  have h := tree_bound hp hq hε ha x y T hT 1 1 zero_le_one zero_le_one
  have hm : (cost T : ℝ) * ε ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hε).trans hb
  linarith only [h, mul_le_mul_of_nonneg_right hm (abs_nonneg (x-y)),
    le_max_left (risk p x T) (risk q y T), le_max_right (risk p x T) (risk q y T)]

#print axioms affinity_le_one
#print axioms leaf_bound
#print axioms tree_bound
#print axioms lower_risk


theorem sqrt_loss {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y * (Real.sqrt x - Real.sqrt y)^2 ≤ (x-y)^2 := by
  have h : y ≤ (Real.sqrt x + Real.sqrt y)^2 := by
    nlinarith [Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y]
  have he : (Real.sqrt x + Real.sqrt y) * (Real.sqrt x - Real.sqrt y) = x-y := by
    nlinarith only [Real.sq_sqrt hx, Real.sq_sqrt hy]
  calc
    _ ≤ (Real.sqrt x + Real.sqrt y)^2 * (Real.sqrt x - Real.sqrt y)^2 :=
      mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = _ := by rw [← mul_pow, he]

/-- Binary chi-squared estimate suffices for the affinity bound. -/
theorem chi_to_affinity {p q e : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 < q)
    (hq' : q < 1) (h : (p-q)^2 ≤ 2*e*q*(1-q)) : 1 - affinity p q ≤ e := by
  have h1 : (Real.sqrt p - Real.sqrt q)^2 ≤ 2*e*(1-q) := by
    apply le_of_mul_le_mul_left _ hq
    linarith only [sqrt_loss hp hq.le, h]
  have h2 : (Real.sqrt (1-p) - Real.sqrt (1-q))^2 ≤ 2*e*q := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hq')
    linarith only [sqrt_loss (sub_nonneg.mpr hp') (sub_nonneg.mpr hq'.le), h]
  unfold affinity
  linarith only [h1, h2, Real.sq_sqrt hp, Real.sq_sqrt hq.le,
    Real.sq_sqrt (sub_nonneg.mpr hp'), Real.sq_sqrt (sub_nonneg.mpr hq'.le)]

/-- Any finite random seed chosen independently of the unknown state may
select a different adaptive strategy, including its stopping rule. -/
theorem seeded_bound {p q : ℕ → ℝ} {ε : ℝ} {n : ℕ} {ι : Type*} [Fintype ι]
    (hp : Valid p) (hq : Valid q) (hε : 0 ≤ ε)
    (ha : ∀ j : ℕ, 2 ≤ j → 1 - affinity (p j) (q j) ≤ j * ε)
    (hb : (n : ℝ) * ε ≤ 1/4) (x y : ℝ) (T : ι → Tree)
    (hT : ∀ i, admissible (T i)) (hc : ∀ i, cost (T i) ≤ n)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    |x-y|/8 ≤ max (∑ i, w i * risk p x (T i)) (∑ i, w i * risk q y (T i)) := by
  have he (i : ι) : w i * (|x-y|/4) ≤ w i * risk p x (T i) + w i * risk q y (T i) := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    have h := tree_bound hp hq hε ha x y (T i) (hT i) 1 1 zero_le_one zero_le_one
    have hm : (cost (T i) : ℝ) * ε ≤ 1/4 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc i) hε).trans hb
    linarith only [h, mul_le_mul_of_nonneg_right hm (abs_nonneg (x-y))]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
  rw [← Finset.sum_mul, hw1, one_mul, Finset.sum_add_distrib] at hh
  linarith only [hh, le_max_left (∑ i, w i * risk p x (T i)) (∑ i, w i * risk q y (T i)),
    le_max_right (∑ i, w i * risk p x (T i)) (∑ i, w i * risk q y (T i))]

/-- Choosing t = c n^(−1/m) converts an order-uniform information estimate
C j t^m and a linear separation into the n^(−1/m) risk lower bound.
For the mixed-state claim m = 2D−3, including m = 5 for two qubits. -/
theorem scaled_bound {p q : ℕ → ℝ} {C c δ t x y : ℝ} {m n : ℕ} {ι : Type*} [Fintype ι]
    (hp : Valid p) (hq : Valid q) (hm : 0 < m) (hn : 0 < n)
    (hC : 0 ≤ C) (hc : 0 < c) (ht : t = c * (n : ℝ) ^ (-1 / (m : ℝ)))
    (hb : C * c^m ≤ 1/4) (hgap : δ*t ≤ |x-y|)
    (ha : ∀ j : ℕ, 2 ≤ j → 1 - affinity (p j) (q j) ≤ j * (C * t^m))
    (T : ι → Tree) (hT : ∀ i, admissible (T i)) (hcost : ∀ i, cost (T i) ≤ n)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    (δ*c/8) * (n : ℝ) ^ (-1 / (m : ℝ)) ≤
      max (∑ i, w i * risk p x (T i)) (∑ i, w i * risk q y (T i)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have ht' : 0 < t := by rw [ht]; positivity
  have hbudget : (n : ℝ) * (C*t^m) ≤ 1/4 := by
    rw [ht, mul_pow, ← Real.rpow_mul_natCast hn'.le, div_mul_cancel₀ _ hm'.ne',
      Real.rpow_neg_one]
    exact le_trans (le_of_eq (show (n : ℝ) * (C * (c ^ m * (n : ℝ)⁻¹)) =
      C * c ^ m by field_simp)) hb
  apply le_trans _ (seeded_bound hp hq (by positivity) ha hbudget x y T hT hcost w hw hw1)
  rw [ht] at hgap
  linarith only [hgap]

#print axioms sqrt_loss
#print axioms chi_to_affinity
#print axioms seeded_bound
#print axioms scaled_bound
end
end AdaptiveBinary
