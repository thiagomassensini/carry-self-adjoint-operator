import CarrySelfAdjointOperator.C2RidgeTest
import CarrySelfAdjointOperator.CompletedNativeGeometricLowOrderClosure
import CarrySelfAdjointOperator.CompletedNativeShiftedHankelEighthGate

/-!
# Unconditional C2 crossed lower bounds in dimensions one and two

These are consequences of the existing theta certificates. Higher orders
remain explicit premises of the final equivalence.
-/

namespace CarrySelfAdjointOperator
noncomputable section
open scoped Matrix
open Filter ChiralReturn
set_option autoImplicit false

private theorem first_prefix (odd : Bool) :
    (momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment odd.toNat 1).PosDef := by
  cases odd
  · have eq : momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment 0 1 =
        hankelGram canonicalCompletedNativeLogDerivativeMoment 1 := by
      ext i j
      simp [momentHankelPrefix, hankelGram]
    rw [Bool.toNat_false, eq]
    exact canonicalCompletedNativeHankelGram_one_posDef
  · have eq : momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment 1 1 =
        shiftedHankel canonicalCompletedNativeLogDerivativeMoment 1 := by
      ext i j
      simp [momentHankelPrefix, shiftedHankel]
    rw [Bool.toNat_true, eq]
    exact canonicalCompletedNativeShiftedHankel_one_posDef

private theorem second_det (odd : Bool) :
    0 < (momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment odd.toNat 2).det := by
  cases odd
  · have eq : momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment 0 2 =
        hankelGram canonicalCompletedNativeLogDerivativeMoment 2 := by
      ext i j
      simp [momentHankelPrefix, hankelGram]
    rw [Bool.toNat_false, eq]
    exact canonicalCompletedNativeHankel_two_det_pos
  · have eq : momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment 1 2 =
        shiftedHankel canonicalCompletedNativeLogDerivativeMoment 2 := by
      ext i j
      simp [momentHankelPrefix, shiftedHankel, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
    rw [Bool.toNat_true, eq]
    exact canonicalCompletedNativeShiftedHankel_two_det_pos

private theorem second_prefix (odd : Bool) :
    (momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment odd.toNat 2).PosDef := by
  let A := momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment odd.toNat 2
  have ha : 0 < A 0 0 := by
    have h := (first_prefix odd).det_pos
    simpa [Matrix.det_fin_one, A, momentHankelPrefix] using h
  have hd : 0 < A.det := second_det odd
  have sym : A.IsSymm := momentHankelPrefix_isSymm _ _ _
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr sym)
  intro x hx
  have eq : A 0 0 * (star x ⬝ᵥ (A *ᵥ x)) =
      (A 0 0 * x 0 + A 0 1 * x 1)^2 + A.det * (x 1)^2 := by
    have off : A 1 0 = A 0 1 := congrFun (congrFun sym.eq 0) 1
    simp only [Matrix.det_fin_two, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      star_trivial, off]
    ring
  have hp : 0 < A 0 0 * (star x ⬝ᵥ (A *ᵥ x)) := by
    rw [eq]
    by_cases h : x 1 = 0
    · have h0 : x 0 ≠ 0 := by
        intro hz
        apply hx
        funext i
        fin_cases i
        · exact hz
        · exact h
      simpa [h] using sq_pos_of_ne_zero (mul_ne_zero ha.ne' h0)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero h))
  exact pos_of_mul_pos_right hp ha.le

/-- The signed lower bound is eventually strictly positive for both first
extensions of both sectors at the existing exact-tail cutoff. -/
theorem c2CrossedLower_first_two (odd : Bool) (n : ℕ) (hn : n < 2) (r : ℝ) :
    let v := ridgeHankelProbe canonicalCompletedNativeLogDerivativeMoment odd.toNat n r
    ∀ᶠ k : ℕ in atTop, 0 < c2CrossedLower (n+1) k
      (nativeSourceC2TailCutoff (n+1) k) (ridgeParityInput odd v) := by
  apply c2CrossedLower_eventually_pos_of_prefix
  interval_cases n
  · exact first_prefix odd
  · exact second_prefix odd

/-- Only dimensions at least three remain in the physical criterion. -/
theorem c2RidgeTests_from_three_iff_physical :
    (∀ odd n r, 2 ≤ n → 0 < r → C2RidgeTest odd n r) ↔ HasNativeRidgeReturnBudget := by
  rw [← c2RidgeTests_iff_physical]
  constructor
  · intro higher odd n r hr
    by_cases hn : 2 ≤ n
    · exact higher odd n r hn hr
    apply c2RidgeTest_of_prefix odd n r hr
    interval_cases n
    · exact first_prefix odd
    · exact second_prefix odd
  · exact fun allTests odd n r _ hr => allTests odd n r hr

end
end CarrySelfAdjointOperator
