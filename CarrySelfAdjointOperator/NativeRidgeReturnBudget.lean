import CarrySelfAdjointOperator.RidgeHankelProbe
import CarrySelfAdjointOperator.NativeSourceRelativeReturnBudget

/-!
# Physical return on one regularized direction per extension and parity

The cutoff can depend on the order, parity and ridge. The sign condition
below is a target for estimates on the original carrier, not a proof of it.
-/

namespace CarrySelfAdjointOperator
noncomputable section
open scoped Matrix ComplexConjugate
open Filter ChiralReturn Topology
set_option autoImplicit false

/-- Insert a real direction into one sector of the original parity split. -/
def ridgeParityInput (odd : Bool) {n : ℕ} (v : Fin n → ℝ) : Fin (2*n) → ℂ :=
  let y : Fin n → ℂ := fun i => (v i : ℂ)
  if odd then nativeSourceBoundaryFromParity n 0 y else nativeSourceBoundaryFromParity n y 0

theorem ridgeParity_energy (odd : Bool) {n : ℕ} (v : Fin n → ℝ) :
    nativeSourceFiniteBoundaryEnergy (2*n) (ridgeParityInput odd v) =
      4 * (v ⬝ᵥ (momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment
        odd.toNat n *ᵥ v)) := by
  cases odd <;>
    simp [ridgeParityInput, nativeSourceFiniteBoundaryEnergy_even_split,
      nativeSourceEvenBoundaryPhase_fromParity, nativeSourceOddBoundaryPhase_fromParity,
      primeDepthGeometricMoment_eq_canonical, momentHankelPrefix, Matrix.mulVec,
      dotProduct, Finset.mul_sum, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
      mul_left_comm, mul_comm, mul_assoc]

/-- Only the specified probe is tested. Arbitrarily late cutoffs suffice. -/
def HasNativeRidgeReturnBudget : Prop :=
  ∀ (odd : Bool) (n : ℕ) (r : ℝ), 0 < r →
    let v := ridgeHankelProbe canonicalCompletedNativeLogDerivativeMoment odd.toNat n r
    let x := ridgeParityInput odd v
    ∃ᶠ k : ℕ in atTop,
      ‖nativeSourceOriginalReturn (n+1) k x‖^2 ≤
        ‖nativeSourceOriginalIncident (n+1) k x‖^2 + 2*r*(v ⬝ᵥ v)

private theorem ridge_physical_limit (n : ℕ) (x : Fin (2*n) → ℂ) :
    Tendsto (fun k => ‖nativeSourceOriginalReturn n k x‖^2 -
      ‖nativeSourceOriginalIncident n k x‖^2) atTop
      (nhds (-nativeSourceFiniteBoundaryEnergy (2*n) x / 2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h : 0 < ‖x‖^2 + 1 := by positivity
  filter_upwards [nativeSourceOriginal_synthesis_eventually_energy_control n
    (ε / (‖x‖^2 + 1)) (div_pos hε h)] with k hk
  have hsmall : ε / (‖x‖^2 + 1) * ‖x‖^2 < ε := by
    calc
      _ < ε / (‖x‖^2 + 1) * (‖x‖^2 + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (div_pos hε h)
      _ = ε := div_mul_cancel₀ ε h.ne'
  rw [Real.dist_eq, abs_lt]
  obtain ⟨lo, hi⟩ := abs_le.mp (hk x)
  constructor <;> linarith

private theorem ridge_sector (budget : HasNativeRidgeReturnBudget) (odd : Bool) :
    ∀ n, (momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment odd.toNat n).PosDef := by
  apply momentHankelPrefix_posDef_of_all_posSemidef_of_noFiniteMomentRelationAt
    _ _ _ (noFiniteMomentRelationAt_of_noFiniteMomentRelation
      canonicalCompletedNativeLogDerivativeMoment_noFiniteMomentRelation _)
  apply hankel_psd_of_ridge_tests
  intro n r hr
  let v := ridgeHankelProbe canonicalCompletedNativeLogDerivativeMoment odd.toNat n r
  let x := ridgeParityInput odd v
  have lim := ridge_physical_limit (n+1) x
  have hu : -nativeSourceFiniteBoundaryEnergy (2*(n+1)) x / 2 ≤ 2*r*(v ⬝ᵥ v) := by
    by_contra! bad
    obtain ⟨k, hk, hgt⟩ := ((budget odd n r hr).and_eventually
      (lim.eventually (Ioi_mem_nhds bad))).exists
    change 2*r*(v ⬝ᵥ v) < ‖nativeSourceOriginalReturn (n+1) k x‖^2 -
      ‖nativeSourceOriginalIncident (n+1) k x‖^2 at hgt
    exact (not_le_of_gt hgt) (sub_le_iff_le_add'.mpr hk)
  unfold x at hu
  rw [ridgeParity_energy] at hu
  change 0 ≤ v ⬝ᵥ (momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment
    odd.toNat (n+1) *ᵥ v) + r * (v ⬝ᵥ v)
  linarith

private theorem ridge_even (n : ℕ) :
    momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment 0 n =
      hankelGram canonicalCompletedNativeLogDerivativeMoment n := by
  ext i j
  simp [momentHankelPrefix, hankelGram]

private theorem ridge_odd (n : ℕ) :
    momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment 1 n =
      shiftedHankel canonicalCompletedNativeLogDerivativeMoment n := by
  ext i j
  simp [momentHankelPrefix, shiftedHankel, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- All orders follow conditionally, using harmonic nonrecurrence only after PSD. -/
theorem canonicalHankelPair_posDef_of_ridgeReturnBudget (budget : HasNativeRidgeReturnBudget) :
    (∀ n, (hankelGram canonicalCompletedNativeLogDerivativeMoment n).PosDef) ∧
    (∀ n, (shiftedHankel canonicalCompletedNativeLogDerivativeMoment n).PosDef) := by
  constructor
  · simpa [ridge_even] using ridge_sector budget false
  · simpa [ridge_odd] using ridge_sector budget true

/-- The budget is also necessary. Strict positivity gives an eventual
strict return deficit on every probe, independently of the allowed slack. -/
theorem ridgeReturnBudget_iff_canonicalHankelPair_posDef :
    HasNativeRidgeReturnBudget ↔
    (∀ n, (hankelGram canonicalCompletedNativeLogDerivativeMoment n).PosDef) ∧
    (∀ n, (shiftedHankel canonicalCompletedNativeLogDerivativeMoment n).PosDef) := by
  refine ⟨canonicalHankelPair_posDef_of_ridgeReturnBudget, ?_⟩
  rintro ⟨he, ho⟩ odd n r hr
  let v := ridgeHankelProbe canonicalCompletedNativeLogDerivativeMoment odd.toNat n r
  let x := ridgeParityInput odd v
  have pd : (momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment
      odd.toNat (n+1)).PosDef := by
    cases odd
    · simpa [ridge_even] using he (n+1)
    · simpa [ridge_odd] using ho (n+1)
  have vne : v ≠ 0 := by
    have last : v (Fin.last n) = 1 := Fin.snoc_last (α := fun _ => ℝ) _ _
    intro hv
    simp [hv] at last
  have positive : 0 < nativeSourceFiniteBoundaryEnergy (2*(n+1)) x := by
    unfold x
    rw [ridgeParity_energy]
    exact mul_pos (by norm_num) (by simpa only [star_trivial] using pd.dotProduct_mulVec_pos vne)
  have negative : -nativeSourceFiniteBoundaryEnergy (2*(n+1)) x / 2 < 0 := by linarith
  have hp : 0 ≤ 2*r*(v ⬝ᵥ v) := by
    have hv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    positivity
  apply Eventually.frequently
  filter_upwards [(ridge_physical_limit (n+1) x).eventually (Iio_mem_nhds negative)] with k hk
  change ‖nativeSourceOriginalReturn (n+1) k x‖^2 -
    ‖nativeSourceOriginalIncident (n+1) k x‖^2 < 0 at hk
  exact sub_le_iff_le_add'.mp (hk.le.trans hp)

end
end CarrySelfAdjointOperator
