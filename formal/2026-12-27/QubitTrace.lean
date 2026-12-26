import QubitRates
import Mathlib.Analysis.Matrix.Order

/-! The two-qubit loss in terms of the actual partial transpose. -/
set_option autoImplicit false
noncomputable section
namespace QubitTrace
open Matrix QubitCollision QubitRates AdaptiveBinary Polynomial
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {A ρ : M} {x : Fin 4 → ℝ} {t : ℝ}

theorem hermitian_pt (hρ : ρ.IsHermitian) : (pt ρ).IsHermitian := by
  ext i j
  exact hρ.apply (pairIndex i j) (pairIndex j i)

theorem root_sum (hA : A.IsHermitian)
    (he : A.charpoly = ∏ i, (X - C (x i : ℂ))) (f : ℝ → ℝ) :
    ∑ i, f (hA.eigenvalues i) = ∑ i, f (x i) := by
  have hr := hA.roots_charpoly_eq_eigenvalues
  rw [he, Polynomial.roots_prod] at hr
  · simp only [Polynomial.roots_X_sub_C] at hr
    have hm := congrArg (fun a : Multiset ℂ => (a.map (fun z => f z.re)).sum) hr
    simpa [Function.comp_def, Fin.sum_univ_four, add_assoc] using hm.symm
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

def logTrace (ρ : M) := Real.log (CFC.abs (pt ρ)).trace.re

theorem abs_trace (hA : A.IsHermitian) :
    (CFC.abs A).trace.re = ∑ i, |hA.eigenvalues i| := by
  rw [CFC.abs_eq_cfc_norm A, hA.cfc_eq]
  simp [IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Real.norm_eq_abs]

theorem spectral_log_eq (h : Witness t ρ x) : spectralLog x = logTrace ρ := by
  have hh := hermitian_pt h.1.isHermitian
  unfold spectralLog logTrace
  rw [abs_trace hh, root_sum hh h.2.2.2.1 (fun a => |a|)]

/-- Negativity as the sum of the negative parts of the actual eigenvalues. -/
def negativity (hρ : ρ.IsHermitian) : ℝ :=
  ∑ i, max (-(hermitian_pt hρ).eigenvalues i) 0

theorem log_negativity_eq (hρ : ρ.IsHermitian) (ht : ρ.trace = 1) :
    Real.log (1 + 2 * negativity hρ) = logTrace ρ := by
  have hh := hermitian_pt hρ
  have he : (pt ρ).trace = ρ.trace := by
    simp [Matrix.trace, Matrix.diag_apply, pt, pairIndex, Fin.sum_univ_four]
  have hs : ∑ i, hh.eigenvalues i = 1 := by
    have hval := congrArg Complex.re (hh.trace_eq_sum_eigenvalues.symm.trans (he.trans ht))
    simpa using hval
  unfold logTrace negativity
  rw [abs_trace hh, ← hs, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change hh.eigenvalues i + 2 * max (-hh.eigenvalues i) 0 = |hh.eigenvalues i|
  rcases le_total 0 (hh.eigenvalues i) with h|h
  · rw [abs_of_nonneg h, max_eq_right (by linarith)]
    ring
  · rw [abs_of_nonpos h, max_eq_left (by linarith)]
    ring

theorem log_trace_lower {n : ℕ} (hn : 0 < n) :
    let t := 1/1000 * (n : ℝ) ^ (-1/5 : ℝ)
    ∃ (ρ σ : M) (x y : Fin 4 → ℝ),
      Witness t ρ x ∧ Witness t σ y ∧ (pt ρ).PosSemidef ∧ ¬ (pt σ).PosSemidef ∧
      ∀ {ι : Type} [Fintype ι] (T : ι → Tree), (∀ i, admissible (T i)) →
      (∀ i, cost (T i) ≤ n) → ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
      (1/8000000) * (n : ℝ) ^ (-1/5 : ℝ) ≤
        max (∑ i, w i * risk (binary ρ) (logTrace ρ) (T i))
            (∑ i, w i * risk (binary σ) (logTrace σ) (T i)) := by
  intro t
  obtain ⟨ρ, σ, x, y, hρ, hσ, hp, hnp, h⟩ := qubit_lower hn
  refine ⟨ρ, σ, x, y, hρ, hσ, hp, hnp, ?_⟩
  intro ι inst T hT hc w hw hw1
  rw [← spectral_log_eq hρ, ← spectral_log_eq hσ]
  exact h T hT hc w hw hw1

#print axioms hermitian_pt
#print axioms root_sum
#print axioms abs_trace
#print axioms spectral_log_eq
#print axioms log_negativity_eq
#print axioms log_trace_lower

end QubitTrace
