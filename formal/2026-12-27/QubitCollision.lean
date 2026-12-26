import Mathlib.Analysis.Matrix.PosDef
import NewtonConstantCollision
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Explicit order-three moment collision for two qubits

Companion to the two-qubit branch of Theorem global, sections 3.1 and 3.3,
of *Sharp statistical limits of partial-transpose moment measurements*.
Formal construction assisted by OpenAI Codex. The polynomial uses tail roots
0, 3, 4 and h = −1/10. The proof isolates all roots by sign changes.
-/

set_option autoImplicit false

noncomputable section
namespace QubitCollision

open PTMoment Polynomial Finset

def base (t : ℝ) : Fin 4 → ℝ := ![0, 3*t, 4*t, 1-7*t]
def spectrum (q c d a : ℝ) : Fin 4 → ℝ := ![-q, c, d, a]
def poly (t x : ℝ) : ℝ := x * (x - 3*t) * (x - 4*t) * (x - (1-7*t)) - t^3/10
def rescaled (t x : ℝ) : ℝ := x * (x - 3) * (x - 4) * (t*x - (1-7*t)) - 1/10

theorem poly_scale (t x : ℝ) : poly t (t*x) = t^3 * rescaled t x := by
  unfold poly rescaled
  ring

theorem isolate {t : ℝ} (ht : 0 < t) (ht' : t < 1/100) :
    ∃ q c d a : ℝ, t/1000 < q ∧ q < t/4 ∧ 3*t < c ∧ c < 7*t/2 ∧
      7*t/2 < d ∧ d < 4*t ∧ 1-7*t < a ∧ a < 1 ∧
      ∀ i, poly t (spectrum q c d a i) = 0 := by
  have hf : Continuous (rescaled t) := by unfold rescaled; fun_prop
  have hg : Continuous (poly t) := by unfold poly; fun_prop
  have h1 : 0 ∈ Set.Ioo (rescaled t (-1/1000)) (rescaled t (-1/4)) := by
    constructor <;> unfold rescaled <;> linarith
  have h2 : 0 ∈ Set.Ioo (rescaled t 3) (rescaled t (7/2)) := by
    constructor <;> unfold rescaled <;> linarith
  have h3 : 0 ∈ Set.Ioo (rescaled t 4) (rescaled t (7/2)) := by
    constructor <;> unfold rescaled <;> linarith
  have h4 : 0 ∈ Set.Ioo (poly t (1-7*t)) (poly t 1) := by
    constructor
    · unfold poly
      rw [sub_self, mul_zero, zero_sub]
      exact neg_neg_of_pos (by positivity)
    · have hh : 1/4 < (1 - 3*t) * (1 - 4*t) := by nlinarith
      have hsq : t^2 < 1 := by nlinarith
      unfold poly
      nlinarith [mul_lt_mul_of_pos_right hh ht, mul_lt_mul_of_pos_right hsq ht]
  obtain ⟨w, hw, hw'⟩ := intermediate_value_Ioo' (by norm_num) hf.continuousOn h1
  obtain ⟨y, hy, hy'⟩ := intermediate_value_Ioo (by norm_num) hf.continuousOn h2
  obtain ⟨z, hz, hz'⟩ := intermediate_value_Ioo' (by norm_num) hf.continuousOn h3
  obtain ⟨a, ha, ha'⟩ := intermediate_value_Ioo (by linarith) hg.continuousOn h4
  refine ⟨-(t*w), t*y, t*z, a, ?_, ?_, ?_, ?_, ?_, ?_, ha.1, ha.2, ?_⟩
  · nlinarith [hw.2]
  · nlinarith [hw.1]
  · nlinarith [hy.1]
  · nlinarith [hy.2]
  · nlinarith [hz.1]
  · nlinarith [hz.2]
  · intro i
    fin_cases i <;> simp [spectrum, poly_scale, hw', hy', hz', ha']

theorem rootPoly_prod (x : Fin 4 → ℝ) : rootPoly x = ∏ i, (X - C (x i)) := rfl

theorem rootPoly_degree (x : Fin 4 → ℝ) : (rootPoly x).degree = 4 := by
  rw [rootPoly_prod, degree_eq_natDegree (monic_prod_X_sub_C _ _).ne_zero,
    natDegree_prod_of_monic (h := fun i _ => monic_X_sub_C (x i))]
  simp

theorem evaluate (t x : ℝ) : (rootPoly (base t) + C (-(t^3/10))).eval x = poly t x := by
  simp [rootPoly_prod, Fin.prod_univ_four, base, poly]
  ring

theorem factorization {t q c d a : ℝ} (hq : 0 < q) (hc : 0 < c) (hcd : c < d) (hda : d < a)
    (hy : ∀ i, poly t (spectrum q c d a i) = 0) :
    rootPoly (spectrum q c d a) = rootPoly (base t) + C (-(t^3/10)) := by
  have hi : Function.Injective (spectrum q c d a) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [spectrum] at h ⊢ <;> linarith
  have hdeg : (C (-(t^3/10))).degree < (rootPoly (base t)).degree := by
    rw [rootPoly_degree]
    exact degree_C_le.trans_lt (by norm_num)
  apply Polynomial.eq_of_degree_le_of_eval_index_eq univ hi.injOn
  · simp [rootPoly_degree]
  · rw [degree_add_eq_left_of_degree_lt hdeg, rootPoly_degree, rootPoly_degree]
  · rw [leadingCoeff_add_of_degree_lt' hdeg, rootPoly_prod, rootPoly_prod,
      (monic_prod_X_sub_C _ _).leadingCoeff, (monic_prod_X_sub_C _ _).leadingCoeff]
  · intro i _
    rw [evaluate, hy, rootPoly_prod, eval_prod]
    exact Finset.prod_eq_zero (mem_univ i) (by simp)

#print axioms poly_scale
#print axioms isolate
#print axioms rootPoly_prod
#print axioms rootPoly_degree
#print axioms evaluate
#print axioms factorization


open Matrix
open scoped ComplexOrder

abbrev M := Matrix (Fin 4) (Fin 4) ℂ

/-- The ordered indices 00, 01, 10, 11 are 0, 1, 2, 3. -/
def pairIndex (i j : Fin 4) : Fin 4 := ⟨i.val / 2 * 2 + j.val % 2, by omega⟩

/-- Partial transpose on the second local qubit in the product basis. -/
def pt (ρ : M) : M := Matrix.of fun i j => ρ (pairIndex i j) (pairIndex j i)

def density (q c d a : ℝ) : M :=
  !![a, 0, 0, ↑((d+q)/2);
     0, ↑((d-q)/2), 0, 0;
     0, 0, ↑((d-q)/2), 0;
     ↑((d+q)/2), 0, 0, c]

theorem density_trace (q c d a : ℝ) :
    (density q c d a).trace = ↑(p (spectrum q c d a) 1) := by
  simp [density, trace, Matrix.diag, p, spectrum, Fin.sum_univ_four]
  ring

theorem density_positive {q c d a : ℝ} (hq : 0 ≤ q) (hd : q < d)
    (hc : (d+q)/2 < c) (ha : (d+q)/2 < a) : (density q c d a).PosDef := by
  let v : Fin 4 → ℂ := ![1,0,0,1]
  let w : Fin 4 → ℂ := ![↑(a-(d+q)/2), ↑((d-q)/2), ↑((d-q)/2), ↑(c-(d+q)/2)]
  have hw : ∀ i, 0 < w i := by
    intro i
    fin_cases i
    · exact Complex.zero_lt_real.mpr (sub_pos.mpr ha)
    · exact Complex.zero_lt_real.mpr (by linarith : 0 < (d-q)/2)
    · exact Complex.zero_lt_real.mpr (by linarith : 0 < (d-q)/2)
    · exact Complex.zero_lt_real.mpr (sub_pos.mpr hc)
  have he : density q c d a = diagonal w +
      (↑((d+q)/2) : ℂ) • vecMulVec v (star v) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [density, w, v, Matrix.vecMulVec]
  rw [he]
  exact (Matrix.PosDef.diagonal hw).add_posSemidef
    ((Matrix.posSemidef_vecMulVec_self_star v).smul
      (Complex.zero_le_real.mpr (by linarith : 0 ≤ (d+q)/2)))

theorem pt_formula (q c d a : ℝ) :
    pt (density q c d a) =
      (!![a, 0, 0, 0;
          0, ↑((d-q)/2), ↑((d+q)/2), 0;
          0, ↑((d+q)/2), ↑((d-q)/2), 0;
          0, 0, 0, c] : M) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def basis : M := !![0,0,0,1; 1,0,1,0; -1,0,1,0; 0,1,0,0]
def dual : M := !![0,1/2,-1/2,0; 0,0,0,1; 0,1/2,1/2,0; 1,0,0,0]

theorem dual_basis : dual * basis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [dual, basis, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

theorem pt_diagonal (q c d a : ℝ) :
    pt (density q c d a) = basis *
      (diagonal (fun i => (spectrum q c d a i : ℂ)) * dual) := by
  rw [pt_formula]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dual, basis, Matrix.mul_apply, Fin.sum_univ_four, diagonal_apply, spectrum] <;> ring

theorem pt_characteristic (q c d a : ℝ) :
    (pt (density q c d a)).charpoly =
      ∏ i, (X - C (spectrum q c d a i : ℂ)) := by
  rw [pt_diagonal, Matrix.charpoly_mul_comm, Matrix.mul_assoc, dual_basis, Matrix.mul_one,
    Matrix.charpoly_diagonal]

theorem ppt {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (pt (density 0 c d a)).PosSemidef := by
  let v : Fin 4 → ℂ := ![0,1,1,0]
  let w : Fin 4 → ℂ := ![a, 0, 0, c]
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    fin_cases i <;> simp [w, ha, hc]
  have he : pt (density 0 c d a) = diagonal w +
      (↑(d/2) : ℂ) • vecMulVec v (star v) := by
    rw [pt_formula]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [w, v, Matrix.vecMulVec]
  rw [he]
  exact (Matrix.PosSemidef.diagonal hw).add
    ((Matrix.posSemidef_vecMulVec_self_star v).smul
      (Complex.zero_le_real.mpr (by positivity : 0 ≤ d/2)))

theorem npt {q c d a : ℝ} (hq : 0 < q) : ¬ (pt (density q c d a)).PosSemidef := by
  intro hp
  let v : Fin 4 → ℂ := ![0,1,-1,0]
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hp).2 v
  have he : star v ⬝ᵥ (pt (density q c d a) *ᵥ v) = ↑(-2*q) := by
    rw [pt_formula]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, v]
    ring
  rw [he, Complex.zero_le_real] at h
  linarith

#print axioms density_trace
#print axioms density_positive
#print axioms pt_formula
#print axioms dual_basis
#print axioms pt_diagonal
#print axioms pt_characteristic
#print axioms ppt
#print axioms npt


theorem pt_power (q c d a : ℝ) (k : ℕ) :
    ((pt (density q c d a)) ^ k).trace = Complex.ofReal (p (spectrum q c d a) k) := by
  let D : M := diagonal (fun i => (spectrum q c d a i : ℂ))
  have hm : pt (density q c d a) * basis = basis * D := by
    rw [pt_diagonal, Matrix.mul_assoc, Matrix.mul_assoc, dual_basis, Matrix.mul_one]
  have hp (j : ℕ) : (pt (density q c d a)) ^ j * basis = basis * D ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Matrix.mul_assoc, hm, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, pow_succ]
  have hleft : basis * dual = 1 := mul_eq_one_comm.mp dual_basis
  calc
    _ = (((pt (density q c d a)) ^ k * basis) * dual).trace := by
          rw [Matrix.mul_assoc, hleft, Matrix.mul_one]
    _ = (D ^ k).trace := by
          rw [hp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, dual_basis, Matrix.one_mul]
    _ = _ := by simp [D, Matrix.diagonal_pow, p]

/-- Natural logarithm of the sum of absolute partial-transpose eigenvalues. -/
def spectralLog (x : Fin 4 → ℝ) : ℝ := Real.log (∑ i, |x i|)

theorem spectralLog_value {q c d a : ℝ}
    (hq : 0 ≤ q) (hc : 0 ≤ c) (hd : 0 ≤ d) (ha : 0 ≤ a)
    (ht : p (spectrum q c d a) 1 = 1) :
    spectralLog (spectrum q c d a) = Real.log (1 + 2*q) := by
  unfold spectralLog
  congr 1
  simp [Fin.sum_univ_four, p, spectrum, abs_of_nonneg hq, abs_of_nonneg hc,
    abs_of_nonneg hd, abs_of_nonneg ha] at ht ⊢
  linarith

theorem log_gap {t q : ℝ} (ht : 0 < t) (ht' : t < 1/100)
    (hq : t/1000 < q) (hq' : q < t/4) :
    t/1000 ≤ Real.log (1+2*q) ∧ Real.log (1+2*q) ≤ t/2 := by
  have hq0 : 0 < q := by linarith
  have h1 : 0 < 1 + 2*q := by positivity
  constructor
  · apply le_trans _ (Real.one_sub_inv_le_log_of_pos h1)
    rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ h1]
    nlinarith
  · linarith [Real.log_le_sub_one_of_pos h1]

def vacuum : M := density 0 0 0 1

theorem close_to_vacuum {t q c d a : ℝ}
    (ht : 0 < t) (hq : 0 ≤ q) (hq' : q ≤ t/4) (hc : 3*t ≤ c) (hc' : c ≤ 7*t/2)
    (hd : 7*t/2 ≤ d) (hd' : d ≤ 4*t) (ha : 1-7*t ≤ a) (ha' : a ≤ 1) :
    ∀ i j, ‖density q c d a i j - vacuum i j‖ ≤ 7*t := by
  have hv : vacuum = (!![1,0,0,0; 0,0,0,0; 0,0,0,0; 0,0,0,0] : M) := by
    simp [vacuum, density]
  have h1 : ‖(a : ℂ) - 1‖ ≤ 7*t := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have h0 : ‖(0 : ℂ) - 0‖ ≤ 7*t := by rw [sub_zero, norm_zero]; positivity
  have h2 (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 7*t) : ‖(x : ℂ) - 0‖ ≤ 7*t := by
    rw [sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
    exact hx'
  have h3 := h2 ((d+q)/2) (by linarith) (by linarith)
  have h4 := h2 ((d-q)/2) (by linarith) (by linarith)
  have h5 := h2 c (by linarith) (by linarith)
  intro i j
  rw [hv]
  fin_cases i <;> fin_cases j <;> first | exact h0 | exact h1 | exact h3 | exact h4 | exact h5

#print axioms pt_power
#print axioms spectralLog_value
#print axioms log_gap
#print axioms close_to_vacuum


/-- A strict density, its explicit partial-transpose characteristic polynomial
and a uniform entrywise bound against the pure product projector. -/
def Witness (t : ℝ) (ρ : M) (x : Fin 4 → ℝ) : Prop :=
  ρ.PosDef ∧ ρ.trace = 1 ∧
    (∀ i j, ‖ρ i j - vacuum i j‖ ≤ 7*t) ∧
    (pt ρ).charpoly = ∏ i, (X - C (x i : ℂ)) ∧
    ∀ k : ℕ, ((pt ρ) ^ k).trace = Complex.ofReal (p x k)

theorem witness {t q c d a : ℝ}
    (ht : 0 < t) (ht' : t < 1/100) (hq : 0 ≤ q) (hq' : q ≤ t/4)
    (hc : 3*t ≤ c) (hc' : c ≤ 7*t/2) (hd : 7*t/2 ≤ d) (hd' : d ≤ 4*t)
    (ha : 1-7*t ≤ a) (ha' : a ≤ 1)
    (htr : p (spectrum q c d a) 1 = 1) :
    Witness t (density q c d a) (spectrum q c d a) := by
  refine ⟨density_positive hq (by linarith) (by linarith) (by linarith), ?_,
    close_to_vacuum ht hq hq' hc hc' hd hd' ha ha', pt_characteristic _ _ _ _, pt_power _ _ _ _⟩
  rw [density_trace, htr, Complex.ofReal_one]

/-- The two-qubit physical collision, with uniform constants for every
0 < t < 1/100. All moment equalities refer to traces of powers of the
partial-transposed matrices. -/
theorem physical_collision {t : ℝ} (ht : 0 < t) (ht' : t < 1/100) :
    ∃ (ρ σ : M) (x y : Fin 4 → ℝ),
      Witness t ρ x ∧ Witness t σ y ∧ (pt ρ).PosSemidef ∧ ¬ (pt σ).PosSemidef ∧
      (∀ k : ℕ, k < 4 → ((pt ρ)^k).trace = ((pt σ)^k).trace) ∧
      ((pt σ)^4).trace - ((pt ρ)^4).trace = ((2*t^3/5 : ℝ) : ℂ) ∧
      spectralLog x = 0 ∧ t/1000 ≤ spectralLog y ∧ spectralLog y ≤ t/2 := by
  obtain ⟨q, c, d, a, hq, hq', hc, hc', hd, hd', ha, ha', hy⟩ := isolate ht ht'
  have hq0 : 0 < q := by linarith
  have hpoly := factorization hq0 (by linarith : 0 < c) (hc'.trans hd)
    (by linarith : d < a) hy
  have he := lower_power_equal _ _ _ hpoly
  have h4 := top_power_difference _ _ _ (by decide) hpoly
  have hx : base t = spectrum 0 (3*t) (4*t) (1-7*t) := by simp [base, spectrum]
  have hx1 : p (base t) 1 = 1 := by
    simp [p, base, Fin.sum_univ_four]
    ring
  have hy1 := (he 1 (by decide)).symm.trans hx1
  rw [hx] at hx1 he h4
  have hρ := witness ht ht' (le_refl 0) (by linarith) (le_refl _) (by linarith)
    (by linarith) (le_refl _) (le_refl _) (by linarith) hx1
  have hσ := witness ht ht' hq0.le hq'.le hc.le hc'.le hd.le hd'.le ha.le ha'.le hy1
  refine ⟨_, _, _, _, hρ, hσ, ppt (by linarith) (by linarith) (by linarith), npt hq0,
    ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [pt_power, pt_power, he k hk]
  · rw [pt_power, pt_power, ← Complex.ofReal_sub]
    norm_num at h4
    exact congrArg Complex.ofReal (by linarith)
  · rw [spectralLog_value (le_refl _) (by linarith) (by linarith) (by linarith) hx1]
    simp
  · rw [spectralLog_value hq0.le (by linarith) (by linarith) (by linarith) hy1]
    exact log_gap ht ht' hq hq'

#print axioms witness
#print axioms physical_collision

end QubitCollision
