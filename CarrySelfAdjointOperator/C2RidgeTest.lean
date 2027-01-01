import CarrySelfAdjointOperator.C2CrossedLower
import CarrySelfAdjointOperator.NativeRidgeReturnBudget

/-!
# C2 tests with a probe-dependent cutoff

The sufficient direction does not require a prescribed cutoff or a uniform
bound over vectors. The converse uses the cutoff already constructed in C2.
-/

namespace CarrySelfAdjointOperator
noncomputable section
open scoped Matrix
open Filter Topology ChiralReturn
set_option autoImplicit false

/-- Test just one vector for a fixed parity, extension and ridge. -/
def C2RidgeTest (odd : Bool) (n : ℕ) (r : ℝ) : Prop :=
  let v := ridgeHankelProbe canonicalCompletedNativeLogDerivativeMoment odd.toNat n r
  let x := ridgeParityInput odd v
  ∃ᶠ k : ℕ in atTop, ∃ M : ℕ,
    -(r * (v ⬝ᵥ v)) / 2 ≤ c2CrossedLower (n+1) k M x

theorem c2RidgeTest_implies_regularized_sign (odd : Bool) (n : ℕ) (r : ℝ)
    (ht : C2RidgeTest odd n r) :
    let v := ridgeHankelProbe canonicalCompletedNativeLogDerivativeMoment odd.toNat n r
    0 ≤ v ⬝ᵥ (momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment
      odd.toNat (n+1) *ᵥ v) + r * (v ⬝ᵥ v) := by
  let v := ridgeHankelProbe canonicalCompletedNativeLogDerivativeMoment odd.toNat n r
  let x := ridgeParityInput odd v
  have lb : -(r * (v ⬝ᵥ v)) / 2 ≤ nativeSourceFiniteBoundaryEnergy (2*(n+1)) x / 8 := by
    by_contra! bad
    unfold C2RidgeTest at ht
    obtain ⟨k, ⟨M, hm⟩, hk⟩ := (ht.and_eventually
      ((c2FullPairing_limit (n+1) x).eventually (Iio_mem_nhds bad))).exists
    change c2FullPairing (n+1) k x < -(r * (v ⬝ᵥ v)) / 2 at hk
    exact hk.not_ge (hm.trans (sub_nonneg.mp (c2CrossedLower_bounds (n+1) k M x).1))
  unfold x at lb
  rw [ridgeParity_energy] at lb
  change 0 ≤ v ⬝ᵥ (momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment
    odd.toNat (n+1) *ᵥ v) + r * (v ⬝ᵥ v)
  linarith

/-- Local converse for a single prefix. No sign assumption on other orders. -/
theorem c2CrossedLower_eventually_pos_of_prefix (odd : Bool) (n : ℕ) (r : ℝ)
    (pd : (momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment
      odd.toNat (n+1)).PosDef) :
    let v := ridgeHankelProbe canonicalCompletedNativeLogDerivativeMoment odd.toNat n r
    ∀ᶠ k : ℕ in atTop, 0 < c2CrossedLower (n+1) k
      (nativeSourceC2TailCutoff (n+1) k) (ridgeParityInput odd v) := by
  let v := ridgeHankelProbe canonicalCompletedNativeLogDerivativeMoment odd.toNat n r
  have vne : v ≠ 0 := by
    have last : v (Fin.last n) = 1 := Fin.snoc_last (α := fun _ => ℝ) _ _
    intro hv
    simp [hv] at last
  have pos : 0 < nativeSourceFiniteBoundaryEnergy (2*(n+1)) (ridgeParityInput odd v) / 8 := by
    rw [ridgeParity_energy]
    exact div_pos (mul_pos (by norm_num)
      (by simpa only [star_trivial] using pd.dotProduct_mulVec_pos vne)) (by norm_num)
  exact (c2CrossedLower_limit (n+1) (ridgeParityInput odd v)).eventually (Ioi_mem_nhds pos)

theorem c2RidgeTest_of_prefix (odd : Bool) (n : ℕ) (r : ℝ) (hr : 0 < r)
    (pd : (momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment
      odd.toNat (n+1)).PosDef) : C2RidgeTest odd n r := by
  let v := ridgeHankelProbe canonicalCompletedNativeLogDerivativeMoment odd.toNat n r
  have hv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h : -(r * (v ⬝ᵥ v)) / 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg hr.le hv)) (by norm_num)
  apply Eventually.frequently
  filter_upwards [c2CrossedLower_eventually_pos_of_prefix odd n r pd] with k hk
  exact ⟨nativeSourceC2TailCutoff (n+1) k, h.trans hk.le⟩

theorem c2RidgeTests_iff_physical :
    (∀ odd n r, 0 < r → C2RidgeTest odd n r) ↔ HasNativeRidgeReturnBudget := by
  rw [ridgeReturnBudget_iff_canonicalHankelPair_posDef]
  have even (n : ℕ) : momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment 0 n =
      hankelGram canonicalCompletedNativeLogDerivativeMoment n := by
    ext i j
    simp [momentHankelPrefix, hankelGram]
  have oddEq (n : ℕ) : momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment 1 n =
      shiftedHankel canonicalCompletedNativeLogDerivativeMoment n := by
    ext i j
    simp [momentHankelPrefix, shiftedHankel, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  constructor
  · intro budget
    have sector (odd : Bool) : ∀ n, (momentHankelPrefix
        canonicalCompletedNativeLogDerivativeMoment odd.toNat n).PosDef :=
      momentHankelPrefix_posDef_of_all_posSemidef_of_noFiniteMomentRelationAt _ _
        (hankel_psd_of_ridge_tests _ _ fun n r hr =>
          c2RidgeTest_implies_regularized_sign odd n r (budget odd n r hr))
        (noFiniteMomentRelationAt_of_noFiniteMomentRelation
          canonicalCompletedNativeLogDerivativeMoment_noFiniteMomentRelation _)
    exact ⟨by simpa [even] using sector false, by simpa [oddEq] using sector true⟩
  · rintro ⟨he, ho⟩ odd n r hr
    apply c2RidgeTest_of_prefix odd n r hr
    cases odd
    · simpa [even] using he (n+1)
    · simpa [oddEq] using ho (n+1)

end
end CarrySelfAdjointOperator
