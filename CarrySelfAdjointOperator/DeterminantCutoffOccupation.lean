import CarrySelfAdjointOperator.CutoffOccupationLedger
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinantal occupation after complete kernel synthesis

Multilinearity retains every subset of rows. Rank-one transport follows
from alternation before any signs or scalar bounds are taken. The statements
apply pointwise to the crossed matrices, with signed finite recombination.
-/

namespace CarrySelfAdjointOperator
noncomputable section
open scoped BigOperators Matrix
set_option autoImplicit false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Choose the rows occupied by the tail, keeping every other row from the head. -/
def occupationRows (H T : Matrix ι ι ℝ) (S : Finset ι) : Matrix ι ι ℝ :=
  S.piecewise T H

/-- Exact expansion by subsets, with no division or positivity hypothesis. -/
theorem det_occupation_expansion (H T : Matrix ι ι ℝ) (t : ℝ) :
    (H + t • T).det = ∑ S : Finset ι, t^S.card * (occupationRows H T S).det := by
  classical
  let f := (Matrix.detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ).toMultilinearMap
  change f (H + t • T) = _
  rw [add_comm]
  change f ((fun i => t • T i) + (fun i => H i)) = _
  rw [f.map_add_univ]
  apply Finset.sum_congr rfl
  intro S _
  have eq : S.piecewise (fun i => t • T i) (fun i => H i) =
      fun i => (if i ∈ S then t else 1) • (occupationRows H T S i) := by
    funext i j
    by_cases hi : i ∈ S <;> simp [occupationRows, Finset.piecewise, hi]
  rw [eq, f.map_smul_univ]
  change (∏ i : ι, if i ∈ S then t else 1) * (occupationRows H T S).det = _
  congr 1
  simp [Finset.prod_ite_mem]

/-- Alternation removes every occupation of two or more proportional tail rows. -/
theorem occupationRows_rankOne_zero (H : Matrix ι ι ℝ) (u v : ι → ℝ)
    (S : Finset ι) (hS : 1 < S.card) :
    (occupationRows H (Matrix.vecMulVec u v) S).det = 0 := by
  classical
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hS
  let c : ι → ℝ := fun k => if k ∈ S then u k else 1
  let W : Matrix ι ι ℝ := S.piecewise (fun _ => v) H
  have eq : occupationRows H (Matrix.vecMulVec u v) S = fun k => c k • W k := by
    funext k l
    by_cases hk : k ∈ S <;> simp [occupationRows, c, W, Finset.piecewise, hk, Matrix.vecMulVec_apply]
  rw [eq]
  change (Matrix.detRowAlternating.toMultilinearMap (fun k => c k • W k)) = 0
  rw [MultilinearMap.map_smul_univ]
  have hW : W.det = 0 := Matrix.det_zero_of_row_eq hij (by
    funext k
    simp [W, hi, hj])
  change (∏ k, c k) * W.det = 0
  simp [hW]

/-- Rank-one determinant changes are exactly affine, including singular heads. -/
theorem det_rankOne_affine (H : Matrix ι ι ℝ) (u v : ι → ℝ) (t : ℝ) :
    (H + t • Matrix.vecMulVec u v).det =
      H.det + t * ((H + Matrix.vecMulVec u v).det - H.det) := by
  classical
  let T := Matrix.vecMulVec u v
  have ht := det_occupation_expansion H T t
  have h1 := det_occupation_expansion H T 1
  have h0 := det_occupation_expansion H T 0
  simp only [zero_smul, add_zero, one_smul] at h0 h1
  change (H + t • T).det = _
  rw [ht, h1, h0]
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hs : 1 < S.card
  · have hz : (occupationRows H T S).det = 0 := occupationRows_rankOne_zero H u v S hs
    rw [hz]
    ring
  · have hc : S.card = 0 ∨ S.card = 1 := by omega
    rcases hc with h | h <;> simp [h]

/-- The exact cutoff flux factor in a crossed determinant. -/
theorem det_occupation_cutoff_flux (H T : Matrix ι ι ℝ) (u v : ι → ℝ) (t : ℝ) :
    ((H + Matrix.vecMulVec u v) + t • (T - Matrix.vecMulVec u v)).det -
      (H + t • T).det =
      (1-t)*(((H + t • T) + Matrix.vecMulVec u v).det - (H + t • T).det) := by
  have eq : (H + Matrix.vecMulVec u v) + t • (T - Matrix.vecMulVec u v) =
      (H + t • T) + (1-t) • Matrix.vecMulVec u v := by
    ext i j
    simp
    ring
  rw [eq, det_rankOne_affine]
  ring

/-- Aggregate occupations of a given cardinality, without dropping any subset. -/
def occupationCoefficient (H T : Matrix ι ι ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = k),
    (occupationRows H T S).det

theorem det_occupation_quartic (H T : Matrix (Fin 4) (Fin 4) ℝ) (t : ℝ) :
    (H+t • T).det = occupationQuartic
      (occupationCoefficient H T 0) (occupationCoefficient H T 1)
      (occupationCoefficient H T 2) (occupationCoefficient H T 3)
      (occupationCoefficient H T 4) t := by
  classical
  have group : (∑ k ∈ Finset.range 5, t^k * occupationCoefficient H T k) =
      ∑ S : Finset (Fin 4), t^S.card * (occupationRows H T S).det := by
    simp only [occupationCoefficient, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    have hc : S.card < 5 := by
      have h := S.card_le_univ
      simpa using Nat.lt_succ_of_le h
    rw [Finset.sum_ite_eq]
    simp [hc]
  rw [det_occupation_expansion, ← group]
  norm_num [Finset.sum_range_succ, occupationQuartic]
  ring

/-- Signed finite quadrature or other linear recombination: the rank-one
cutoff flux is still exact, even when individual weights are negative. -/
theorem det_occupation_weighted_flux {β : Type*} (S : Finset β)
    (w : β → ℝ) (H T : β → Matrix ι ι ℝ) (u v : β → ι → ℝ) (t : ℝ) :
    (∑ j ∈ S, w j * ((H j + Matrix.vecMulVec (u j) (v j)) +
      t • (T j - Matrix.vecMulVec (u j) (v j))).det) -
      (∑ j ∈ S, w j * (H j + t • T j).det) =
      (1-t) * ∑ j ∈ S, w j * (((H j+t • T j) +
        Matrix.vecMulVec (u j) (v j)).det - (H j+t • T j).det) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_sub, det_occupation_cutoff_flux]
  ring

/-- The quartic occupation law survives arbitrary signed finite recombination. -/
theorem det_occupation_weighted_quartic {β : Type*} (S : Finset β)
    (w : β → ℝ) (H T : β → Matrix (Fin 4) (Fin 4) ℝ) (t : ℝ) :
    (∑ j ∈ S, w j * (H j+t • T j).det) = occupationQuartic
      (∑ j ∈ S, w j * occupationCoefficient (H j) (T j) 0)
      (∑ j ∈ S, w j * occupationCoefficient (H j) (T j) 1)
      (∑ j ∈ S, w j * occupationCoefficient (H j) (T j) 2)
      (∑ j ∈ S, w j * occupationCoefficient (H j) (T j) 3)
      (∑ j ∈ S, w j * occupationCoefficient (H j) (T j) 4) t := by
  simp_rw [det_occupation_quartic, occupationQuartic, mul_add, ← mul_assoc,
    Finset.sum_add_distrib, ← Finset.sum_mul]

/-- The pure-tail coefficient does not depend on the head. -/
theorem occupationCoefficient_four (H T : Matrix (Fin 4) (Fin 4) ℝ) :
    occupationCoefficient H T 4 = T.det := by
  classical
  have hfilter : (Finset.univ : Finset (Finset (Fin 4))).filter
      (fun S => S.card = 4) = {Finset.univ} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      apply Finset.eq_univ_of_card
      simpa using h
    · intro h
      simp [h]
  unfold occupationCoefficient
  rw [hfilter, Finset.sum_singleton]
  simp [occupationRows]

/-- The rank-one cutoff flux is a cubic after the shared highest occupation
has cancelled. This conclusion does not need invertible crossed matrices. -/
theorem det_occupation_cutoff_cubic (H T : Matrix (Fin 4) (Fin 4) ℝ)
    (u v : Fin 4 → ℝ) (t : ℝ) :
    let D := Matrix.vecMulVec u v
    let e := fun k => occupationCoefficient (H+D) T k - occupationCoefficient H T k
    ((H+D) + t • (T-D)).det - (H+t • T).det =
      (1-t)*(e 0 + e 1*t + e 2*t^2 + e 3*t^3) := by
  dsimp only
  rw [det_occupation_cutoff_flux]
  rw [show (H+t • T)+Matrix.vecMulVec u v =
      (H+Matrix.vecMulVec u v)+t • T by abel]
  rw [det_occupation_quartic (H+Matrix.vecMulVec u v) T t, det_occupation_quartic H T t]
  simp only [occupationQuartic, occupationCoefficient_four]
  ring

end
end CarrySelfAdjointOperator
