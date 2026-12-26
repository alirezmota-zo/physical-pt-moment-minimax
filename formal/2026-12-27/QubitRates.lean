import QubitCollision
import AdaptiveBinary

/-!
# Uniform binary-shot information bound for the explicit two-qubit pair

This module proves the two-point adaptive risk lower bound for finite seed
spaces. It uses the binary experiment of Paper.tex, lines 88–113.
Formal development assisted by OpenAI Codex.
-/

set_option autoImplicit false
noncomputable section
namespace QubitRates
open QubitCollision AdaptiveBinary PTMoment
open scoped ComplexOrder

def failure (x : Fin 4 → ℝ) (j : ℕ) := (1 - p x j)/2

theorem dominant_gap {t a : ℝ} (ht : 0 < t) (ht' : t < 1/100)
    (ha : 1-7*t < a) (hpoly : poly t a = 0) :
    a - (1-7*t) ≤ t^3 ∧ a ≤ 1-6*t := by
  have h1 : 1/2 < a := by linarith
  have h2 : 1/2 < a - 3*t := by linarith
  have h3 : 1/2 < a - 4*t := by linarith
  have h4 : 1/8 ≤ a*(a-3*t)*(a-4*t) := by
    have he := mul_le_mul h1.le h2.le (by norm_num) (by linarith)
    linarith [mul_le_mul he h3.le (by norm_num) (by nlinarith)]
  have h5 : a-(1-7*t) ≤ t^3 := by
    unfold poly at hpoly
    linarith [mul_le_mul_of_nonneg_right h4 (sub_nonneg.mpr ha.le),
      show 0 < t^3 by positivity]
  have h6 : t^3 ≤ t := by nlinarith [mul_le_mul_of_nonneg_left (show t^2 ≤ 1 by nlinarith) ht.le]
  exact ⟨h5, by linarith⟩

/-- A geometric deficit bound valid for all positive orders, including
orders growing with sample size. -/
theorem dominant_deficit {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (j : ℕ) :
    (j : ℝ) * (1-a) * a^(j-1) ≤ 1-a^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hle := pow_le_pow_of_le_one ha ha' (show j-1 ≤ j by omega)
    have h := mul_le_mul_of_nonneg_left hle
      (show 0 ≤ (j : ℝ) * (1-a) from mul_nonneg (by positivity) (sub_nonneg.mpr ha'))
    rw [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
    linarith

theorem tail {t q c d : ℝ} (hq : |q| ≤ 4*t)
    (hc : |c| ≤ 4*t) (hd : |d| ≤ 4*t) (a : ℝ) (j : ℕ) :
    |p (spectrum q c d a) j - a^j| ≤ 3*(4*t)^j := by
  have H (z : ℝ) (h : |z| ≤ 4*t) : |z^j| ≤ (4*t)^j := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg z) h j
  simp [p, Fin.sum_univ_four, QubitCollision.spectrum]
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (H (-q) (by rwa [abs_neg]))).1,
    (abs_le.mp (H (-q) (by rwa [abs_neg]))).2,
    (abs_le.mp (H c hc)).1, (abs_le.mp (H c hc)).2, (abs_le.mp (H d hd)).1,
    (abs_le.mp (H d hd)).2]

theorem tail_two {t a : ℝ} {j : ℕ} (ht : 0 < t) (ht' : t < 1/100)
    (ha : 1/2 < a) (hj : 2 ≤ j) :
    (4*t)^j ≤ t*a^(j-1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show 2+k-1 = 1+k by omega, pow_add, pow_add, pow_one]
  rw [← mul_assoc]
  exact mul_le_mul (by nlinarith) (pow_le_pow_left₀ (by positivity) (by linarith) k)
    (by positivity) (by nlinarith)

theorem tail_four {t a : ℝ} {j : ℕ} (ht : 0 < t) (ht' : t < 1/100)
    (ha : 1/2 < a) (hj : 4 ≤ j) :
    (4*t)^j ≤ 21*t^3*a^(j-1) := by
  have ha3 := pow_le_pow_left₀ (by norm_num) ha.le 3
  have hb : (4*t)^4 ≤ 21*t^3*a^3 := by
    nlinarith only [mul_le_mul_of_nonneg_right ha3 (by positivity : 0 ≤ t^3),
      mul_le_mul_of_nonneg_right ht'.le (by positivity : 0 ≤ t^3), show 0 < t^3 by positivity]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show 4+k-1 = 3+k by omega, pow_add, pow_add, ← mul_assoc]
  have ha0 : 0 < a := by linarith
  exact mul_le_mul hb (pow_le_pow_left₀ (by positivity) (by linarith) k)
    (by positivity) (by positivity)

def Fits (t a : ℝ) (x : Fin 4 → ℝ) : Prop :=
  1/2 < a ∧ a ≤ 1-6*t ∧ ∀ j : ℕ, |p x j - a^j| ≤ 3*(4*t)^j

theorem bounds {t a : ℝ} {x : Fin 4 → ℝ} (ht : 0 < t) (ht' : t < 1/100)
    (h : Fits t a x) {j : ℕ} (hj : 2 ≤ j) :
    (j : ℝ)*t*a^(j-1) ≤ failure x j ∧ failure x j ≤ 1/2 := by
  obtain ⟨ha, ha', he⟩ := h
  have ha0 : 0 < a := by linarith
  have ha1 : a ≤ 1 := by linarith
  have htail := tail_two ht ht' ha hj
  have hpow : a^(j-1)*a = a^j := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hj' : 2 ≤ (j : ℝ) := by exact_mod_cast hj
  have htj : 2*(t*a^(j-1)) ≤ j*(t*a^(j-1)) :=
    mul_le_mul_of_nonneg_right hj' (by positivity)
  have hdef := dominant_deficit ha0.le ha1 j
  have hbig := mul_le_mul_of_nonneg_right (show 6*t ≤ 1-a by linarith)
    (by positivity : 0 ≤ (j : ℝ)*a^(j-1))
  have hsmall := mul_le_mul_of_nonneg_right (show 3*t ≤ a by linarith)
    (by positivity : 0 ≤ a^(j-1))
  unfold failure
  constructor
  · linarith only [htj, hdef, hbig, htail, (abs_le.mp (he j)).2, show 0 ≤ t*a^(j-1) by positivity]
  · linarith only [hpow, hsmall, htail, (abs_le.mp (he j)).1]

theorem valid {t a : ℝ} {x : Fin 4 → ℝ} (ht : 0 < t) (ht' : t < 1/100)
    (h : Fits t a x) : Valid (failure x) := by
  intro j hj
  have ha : 0 < a := by linarith [h.1]
  obtain ⟨h1, h2⟩ := bounds ht ht' h hj
  exact ⟨(show 0 ≤ (j : ℝ)*t*a^(j-1) by positivity).trans h1, by linarith⟩

theorem comparison {t a b : ℝ} {x y : Fin 4 → ℝ} (ht : 0 < t) (ht' : t < 1/100)
    (hx : Fits t b x) (hy : Fits t a y) (hba : b ≤ a) (hgap : a-b ≤ t^3)
    (he : ∀ j : ℕ, j < 4 → p x j = p y j) (j : ℕ) :
    |failure x j - failure y j| ≤ 64*(j : ℝ)*t^3*a^(j-1) := by
  have ha : 0 < a := by linarith [hy.1]
  have hb : 0 < b := by linarith [hx.1]
  rcases lt_or_ge j 4 with hj | hj
  · unfold failure
    rw [he j hj, sub_self, abs_zero]
    positivity
  have hpow := abs_pow_sub_pow_le b a j
  rw [abs_of_pos ha, abs_of_pos hb, max_eq_right hba, abs_sub_comm b a,
    abs_of_nonneg (sub_nonneg.mpr hba)] at hpow
  have htail := tail_four ht ht' hy.1 hj
  have hmult := mul_le_mul_of_nonneg_right hgap (by positivity : 0 ≤ (j : ℝ)*a^(j-1))
  have hbig := mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (4 : ℝ) ≤ j)
    (by positivity : 0 ≤ t^3*a^(j-1))
  have ht0 : 0 ≤ t^3*a^(j-1) := by positivity
  unfold failure
  rw [abs_le]
  constructor <;> linarith only [htail, hmult, hbig, ht0, (abs_le.mp hpow).1, (abs_le.mp hpow).2,
    (abs_le.mp (hx.2.2 j)).1, (abs_le.mp (hx.2.2 j)).2, (abs_le.mp (hy.2.2 j)).1,
    (abs_le.mp (hy.2.2 j)).2]

/-- The geometric factor a^(j−1) in both bounds removes the need to split
into jt ≤ 1 and jt > 1. The estimate is uniform in the integer order. -/
theorem information {t a b : ℝ} {x y : Fin 4 → ℝ} (ht : 0 < t) (ht' : t < 1/100)
    (hx : Fits t b x) (hy : Fits t a y) (hba : b ≤ a) (hgap : a-b ≤ t^3)
    (he : ∀ j : ℕ, j < 4 → p x j = p y j) (j : ℕ) (hj : 2 ≤ j) :
    1 - affinity (failure x j) (failure y j) ≤ j*(4096*t^5) := by
  have ha : 0 < a := by linarith [hy.1]
  have ha1 : a ≤ 1 := by linarith [hy.2.1]
  have hj0 : 0 < j := by omega
  obtain ⟨hlo, hhi⟩ := bounds ht ht' hy hj
  have hq : 0 < failure y j := (show 0 < (j : ℝ)*t*a^(j-1) by positivity).trans_le hlo
  obtain ⟨hp, hp'⟩ := valid ht ht' hx j hj
  apply chi_to_affinity hp hp' hq (by linarith)
  have hpow := pow_le_one₀ ha.le ha1 (n := j-1)
  have hdiff := pow_le_pow_left₀ (abs_nonneg _) (comparison ht ht' hx hy hba hgap he j) 2
  rw [sq_abs] at hdiff
  have hmul := mul_le_mul hlo (show 1/2 ≤ 1 - failure y j by linarith) (by norm_num) hq.le
  calc
    _ ≤ _ := hdiff
    _ = 2*(j*(4096*t^5))*((j*t*a^(j-1))*(1/2))*a^(j-1) := by ring
    _ ≤ 2*(j*(4096*t^5))*((j*t*a^(j-1))*(1/2)) :=
      mul_le_of_le_one_right (by positivity) hpow
    _ ≤ _ := by
      rw [mul_assoc (2*(j*(4096*t^5))) (failure y j)]
      exact mul_le_mul_of_nonneg_left hmul (by positivity)

#print axioms dominant_gap
#print axioms dominant_deficit
#print axioms tail
#print axioms tail_two
#print axioms tail_four
#print axioms bounds
#print axioms valid
#print axioms comparison
#print axioms information

def binary (ρ : M) (j : ℕ) := (1 - ((pt ρ)^j).trace.re)/2

theorem witness_law {t : ℝ} {ρ : M} {x : Fin 4 → ℝ} (h : Witness t ρ x) :
    binary ρ = failure x := by
  funext j
  unfold binary failure
  rw [h.2.2.2.2 j, Complex.ofReal_re]

/-- A single physical two-point experiment for all order choices. -/
theorem hard_pair {t : ℝ} (ht : 0 < t) (ht' : t < 1/100) :
    ∃ (ρ σ : M) (x y : Fin 4 → ℝ),
      Witness t ρ x ∧ Witness t σ y ∧ (pt ρ).PosSemidef ∧ ¬ (pt σ).PosSemidef ∧
      t/1000 ≤ |spectralLog x - spectralLog y| ∧ Valid (binary ρ) ∧ Valid (binary σ) ∧
      ∀ j : ℕ, 2 ≤ j → 1 - affinity (binary ρ j) (binary σ j) ≤ j*(4096*t^5) := by
  obtain ⟨q, c, d, a, hq, hq', hc, hc', hd, hd', ha, ha', hy⟩ := isolate ht ht'
  have hq0 : 0 < q := by linarith
  have hpoly := factorization hq0 (by linarith : 0 < c) (hc'.trans hd)
    (by linarith : d < a) hy
  have he := lower_power_equal _ _ _ hpoly
  have hx : base t = QubitCollision.spectrum 0 (3*t) (4*t) (1-7*t) := by simp [base, QubitCollision.spectrum]
  have hx1 : p (base t) 1 = 1 := by
    simp [p, base, Fin.sum_univ_four]
    ring
  have hy1 := (he 1 (by decide)).symm.trans hx1
  rw [hx] at hx1 he
  have hρ := witness ht ht' (le_refl 0) (by linarith) (le_refl _) (by linarith)
    (by linarith) (le_refl _) (le_refl _) (by linarith) hx1
  have hσ := witness ht ht' hq0.le hq'.le hc.le hc'.le hd.le hd'.le ha.le ha'.le hy1
  refine ⟨_, _, _, _, hρ, hσ, ppt (by linarith) (by linarith) (by linarith), npt hq0, ?_, ?_⟩
  · rw [spectralLog_value (le_refl _) (by linarith) (by linarith) (by linarith) hx1,
      spectralLog_value hq0.le (by linarith) (by linarith) (by linarith) hy1,
      mul_zero, add_zero, Real.log_one, zero_sub, abs_neg]
    exact (log_gap ht ht' hq hq').1.trans (le_abs_self _)
  · rw [witness_law hρ, witness_law hσ]
    obtain ⟨hgap, htop⟩ := dominant_gap ht ht' ha (hy 3)
    have hfit : Fits t (1-7*t) (QubitCollision.spectrum 0 (3*t) (4*t) (1-7*t)) :=
      ⟨by linarith, by linarith, tail (by rw [abs_le]; constructor <;> linarith)
        (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) _⟩
    have hfit' : Fits t a (QubitCollision.spectrum q c d a) :=
      ⟨by linarith, htop, tail (by rw [abs_le]; constructor <;> linarith)
        (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) _⟩
    exact ⟨valid ht ht' hfit, valid ht ht' hfit', information ht ht' hfit hfit' ha.le hgap he⟩

/-- Two qubits, mixed-state lower direction of Theorem global. The pair
depends only on n. The result allows all order choices and finite random seeds. -/
theorem qubit_lower {n : ℕ} (hn : 0 < n) :
    let t := 1/1000 * (n : ℝ) ^ (-1/5 : ℝ)
    ∃ (ρ σ : M) (x y : Fin 4 → ℝ),
      Witness t ρ x ∧ Witness t σ y ∧ (pt ρ).PosSemidef ∧ ¬ (pt σ).PosSemidef ∧
      ∀ {ι : Type} [Fintype ι] (T : ι → Tree), (∀ i, admissible (T i)) →
      (∀ i, cost (T i) ≤ n) → ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
      (1/8000000) * (n : ℝ) ^ (-1/5 : ℝ) ≤
        max (∑ i, w i * risk (binary ρ) (spectralLog x) (T i))
            (∑ i, w i * risk (binary σ) (spectralLog y) (T i)) := by
  intro t
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1/100 := by
    have h := Real.rpow_le_one_of_one_le_of_nonpos hn' (by norm_num : (-1/5 : ℝ) ≤ 0)
    unfold t
    linarith
  obtain ⟨ρ, σ, x, y, hρ, hσ, hp, hnp, hgap, hvalid, hvalid', ha⟩ := hard_pair ht ht'
  refine ⟨ρ, σ, x, y, hρ, hσ, hp, hnp, ?_⟩
  intro ι inst T hT hc w hw hw1
  have h := scaled_bound (m := 5) (C := 4096) (c := 1/1000) (δ := 1/1000)
    (t := t) (x := spectralLog x) (y := spectralLog y) hvalid hvalid' (by decide) hn
    (by norm_num) (by norm_num) (by norm_num [t]) (by norm_num) (by linarith) ha T hT hc w hw hw1
  norm_num at h ⊢
  exact h

#print axioms witness_law
#print axioms hard_pair
#print axioms qubit_lower
end QubitRates
