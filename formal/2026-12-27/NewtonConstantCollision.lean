import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic

noncomputable section

namespace PTMoment

open Finset Polynomial

variable {R : Type*} [Field R] {D : ℕ}

def rootPoly (x : Fin D → R) : R[X] :=
  ((univ : Finset (Fin D)).val.map fun i => X - C (x i)).prod

def e (x : Fin D → R) (k : ℕ) : R :=
  ((univ : Finset (Fin D)).val.map x).esymm k

def p (x : Fin D → R) (k : ℕ) : R :=
  ∑ i, (x i)^k

theorem rootPoly_coeff (x : Fin D → R) (k : ℕ) (hk : k ≤ D) :
    (rootPoly x).coeff (D-k) = (-1)^k * e x k := by
  unfold rootPoly e
  change (((univ : Finset (Fin D)).val.map ((fun t : R => X - C t) ∘ x)).prod).coeff (D-k) = _
  rw [← Multiset.map_map]
  have hc : ((univ : Finset (Fin D)).val.map x).card = D := by simp
  rw [Multiset.prod_X_sub_C_coeff _ (by omega), hc, (show D - (D - k) = k by omega)]

theorem newton_eval (x : Fin D → R) (k : ℕ) (hk : 0 < k) :
    p x k = (-1)^(k+1) * (k : R) * e x k -
      ∑ a ∈ Finset.antidiagonal k with a.1 ∈ Set.Ioo 0 k,
        (-1)^a.1 * e x a.1 * p x a.2 := by
  have h := congrArg (MvPolynomial.aeval x : MvPolynomial (Fin D) R →ₐ[R] R)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin D) R k hk)
  simpa only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, MvPolynomial.aeval_X,
    e, p] using h

theorem lower_esymm_equal (x y : Fin D → R) (c : R)
    (h : rootPoly y = rootPoly x + C c) (k : ℕ) (hk : k < D) :
    e x k = e y k := by
  have hcoeff := congrArg (fun q : R[X] => q.coeff (D-k)) h
  change (rootPoly y).coeff (D-k) = (rootPoly x + C c).coeff (D-k) at hcoeff
  rw [coeff_add, coeff_C_of_ne_zero (by omega), add_zero,
    rootPoly_coeff y k hk.le, rootPoly_coeff x k hk.le] at hcoeff
  exact (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hcoeff).symm

theorem lower_power_equal (x y : Fin D → R) (c : R)
    (h : rootPoly y = rootPoly x + C c) (k : ℕ) (hk : k < D) :
    p x k = p y k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hz : k = 0
    · subst k; simp [p]
    have hkpos : 0 < k := Nat.pos_of_ne_zero hz
    rw [newton_eval x k hkpos, newton_eval y k hkpos, lower_esymm_equal x y c h k hk]
    congr 1
    apply sum_congr rfl
    intro a ha
    have hm := mem_filter.mp ha
    have hs := Finset.mem_antidiagonal.mp hm.1
    have hpos : 0 < a.1 := hm.2.1
    have hlt : a.1 < k := hm.2.2
    rw [lower_esymm_equal x y c h a.1 (by omega), ih a.2 (by omega) (by omega)]

theorem top_power_difference (x y : Fin D → R) (c : R) (hD : 0 < D)
    (h : rootPoly y = rootPoly x + C c) :
    p y D - p x D = -(D : R) * c := by
  have hcoeff := congrArg (fun q : R[X] => q.coeff (D-D)) h
  change (rootPoly y).coeff (D-D) = (rootPoly x + C c).coeff (D-D) at hcoeff
  rw [coeff_add, Nat.sub_self, coeff_C_zero,
    ← Nat.sub_self D, rootPoly_coeff y D (le_refl D), rootPoly_coeff x D (le_refl D)] at hcoeff
  have he : (-1 : R)^D * (e y D - e x D) = c := by rw [mul_sub, hcoeff]; ring
  have hs :
      (∑ a ∈ Finset.antidiagonal D with a.1 ∈ Set.Ioo 0 D,
        (-1 : R)^a.1 * e y a.1 * p y a.2) =
      ∑ a ∈ Finset.antidiagonal D with a.1 ∈ Set.Ioo 0 D,
        (-1 : R)^a.1 * e x a.1 * p x a.2 := by
    apply sum_congr rfl
    intro a ha
    have hm := mem_filter.mp ha
    have hn := Finset.mem_antidiagonal.mp hm.1
    rw [← lower_esymm_equal x y c h a.1 hm.2.2,
      ← lower_power_equal x y c h a.2 (by have hp := hm.2.1; omega)]
  rw [newton_eval y D hD, newton_eval x D hD, hs, pow_succ]
  calc
    _ = -(D : R) * ((-1)^D * (e y D - e x D)) := by ring
    _ = _ := by rw [he]

#print axioms rootPoly_coeff
#print axioms newton_eval
#print axioms lower_power_equal
#print axioms top_power_difference

end PTMoment
