import CarrySelfAdjointOperator.CutoffOccupationLedger
import CarrySelfAdjointOperator.C2RidgeLowOrders

/-!
# C2 occupation ledger in the existing physical carrier

The occupied tail-tail term here is bilinear, not the Q8 determinant.
Both share the abstract complete-readout ledger. No equality of these
two different material readouts is asserted.
-/

namespace CarrySelfAdjointOperator
noncomputable section
open scoped InnerProductSpace Matrix
open Filter Topology ChiralReturn CPFormal.Analytic.Cp
set_option autoImplicit false

/-- Head plus both signed mixed pairings, before charging the tail-tail norm. -/
def c2OccupationSimple (n k M : ℕ) (x : Fin (2*n) → ℂ) : ℝ :=
  nativeSourceC2CentralLegReadout n k M x +
    (inner ℂ (nativeSourceC2ApproxValue n k M x) (nativeSourceC2CompanionTail n k M x)).im +
    (inner ℂ (nativeSourceC2ValueTail n k M x) (nativeSourceC2ApproxCompanion n k M x)).im

/-- The signed simultaneous occupation of the two tails. -/
def c2OccupationMultiple (n k M : ℕ) (x : Fin (2*n) → ℂ) : ℝ :=
  (inner ℂ (nativeSourceC2ValueTail n k M x) (nativeSourceC2CompanionTail n k M x)).im

theorem c2Occupation_recombine (n k M : ℕ) (x : Fin (2*n) → ℂ) :
    c2OccupationSimple n k M x + c2OccupationMultiple n k M x =
      c2FullPairing n k x := by
  have h := c2CrossedLower_exact n k M x
  unfold c2CrossedLower at h
  unfold c2OccupationSimple c2OccupationMultiple
  linarith

theorem c2OccupationMultiple_bound (n k M : ℕ) (x : Fin (2*n) → ℂ) :
    |c2OccupationMultiple n k M x| ≤
      ‖nativeSourceC2ValueTail n k M x‖ * ‖nativeSourceC2CompanionTail n k M x‖ := by
  unfold c2OccupationMultiple
  exact (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)

/-- The exact signed occupation certificate directly in C2.
Computing the absolute value still requires information on both tails. -/
def c2OccupationLower (n k M : ℕ) (x : Fin (2*n) → ℂ) : ℝ :=
  occupationLower (c2OccupationSimple n k M x) (c2OccupationMultiple n k M x)

theorem c2OccupationLower_bounds (n k M : ℕ) (x : Fin (2*n) → ℂ) :
    c2CrossedLower n k M x ≤ c2OccupationLower n k M x ∧
      c2OccupationLower n k M x ≤ c2FullPairing n k x := by
  constructor
  · have h := c2OccupationMultiple_bound n k M x
    unfold c2OccupationLower occupationLower c2OccupationSimple c2CrossedLower
    linarith
  · rw [← c2Occupation_recombine n k M x]
    exact occupationLower_le_full _ _

/-- The flux is recovered from the change of the signed multiple occupation.
No ordering of cutoffs or positivity of the source is needed for this identity. -/
theorem c2Occupation_flux (n k M N : ℕ) (x : Fin (2*n) → ℂ) :
    c2OccupationSimple n k N x - c2OccupationSimple n k M x =
      c2OccupationMultiple n k M x - c2OccupationMultiple n k N x := by
  linarith [c2Occupation_recombine n k M x, c2Occupation_recombine n k N x]

/-- Keep the two crossed transfer channels and the simultaneous transfer
before the signed readout. This is the actual C2 flux, not a rank-one assumption. -/
theorem c2Occupation_flux_crossed (n k M N : ℕ) (x : Fin (2*n) → ℂ) :
    let U := nativeSourceC2ValueTail n k N x
    let C := nativeSourceC2CompanionTail n k N x
    let dU := nativeSourceC2ValueTail n k M x - U
    let dC := nativeSourceC2CompanionTail n k M x - C
    c2OccupationSimple n k N x - c2OccupationSimple n k M x =
      (inner ℂ U dC).im + (inner ℂ dU C).im + (inner ℂ dU dC).im := by
  dsimp only
  rw [c2Occupation_flux]
  let U := nativeSourceC2ValueTail n k N x
  let C := nativeSourceC2CompanionTail n k N x
  let dU := nativeSourceC2ValueTail n k M x - U
  let dC := nativeSourceC2CompanionTail n k M x - C
  have h := c2CarrierInner_approximation_expansion U C dU dC
  have hu : U+dU = nativeSourceC2ValueTail n k M x := by dsimp [dU]; abel
  have hc : C+dC = nativeSourceC2CompanionTail n k M x := by dsimp [dC]; abel
  rw [hu, hc] at h
  have hi := congrArg Complex.im h
  simp only [Complex.add_im] at hi
  unfold c2OccupationMultiple
  change (inner ℂ (nativeSourceC2ValueTail n k M x)
      (nativeSourceC2CompanionTail n k M x)).im - (inner ℂ U C).im =
    (inner ℂ U dC).im + (inner ℂ dU C).im + (inner ℂ dU dC).im
  linarith

/-- The entire one-sided loss of the absolute-occupation lower endpoint
is twice the positive part of the signed simultaneous occupation. -/
theorem c2OccupationLower_eq_full_sub_positivePart (n k M : ℕ) (x : Fin (2*n) → ℂ) :
    c2OccupationLower n k M x = c2FullPairing n k x -
      2 * max (c2OccupationMultiple n k M x) 0 := by
  rw [← c2Occupation_recombine n k M x]
  unfold c2OccupationLower occupationLower
  rcases le_total (c2OccupationMultiple n k M x) 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h]
    ring
  · rw [abs_of_nonneg h, max_eq_left h]
    ring

/-- For this physical lower endpoint, conservation needs only non-growth
of the positive part, strictly weaker than contraction of the absolute tail. -/
theorem c2OccupationLower_transport_iff (n k M N : ℕ) (x : Fin (2*n) → ℂ) :
    c2OccupationLower n k M x ≤ c2OccupationLower n k N x ↔
      max (c2OccupationMultiple n k N x) 0 ≤ max (c2OccupationMultiple n k M x) 0 := by
  rw [c2OccupationLower_eq_full_sub_positivePart, c2OccupationLower_eq_full_sub_positivePart]
  constructor <;> intro h <;> linarith

/-- A contraction of signed tail-tail occupation preserves the certified
lower endpoint at a fixed radial node, in the actual C2 carrier. -/
theorem c2OccupationLower_transport (n k M N : ℕ) (x : Fin (2*n) → ℂ)
    (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1)
    (ht : c2OccupationMultiple n k N x =
      c2OccupationMultiple n k M x - a*c2OccupationMultiple n k M x) :
    c2OccupationLower n k M x ≤ c2OccupationLower n k N x := by
  have hm : c2OccupationSimple n k N x =
      c2OccupationSimple n k M x + a*c2OccupationMultiple n k M x := by
    linarith [c2Occupation_flux n k M N x]
  unfold c2OccupationLower
  rw [hm, ht]
  exact occupationLower_transport _ _ _ ha hb

theorem c2OccupationLower_limit (n : ℕ) (x : Fin (2*n) → ℂ) :
    Tendsto (fun k => c2OccupationLower n k (nativeSourceC2TailCutoff n k) x)
      atTop (𝓝 (nativeSourceFiniteBoundaryEnergy (2*n) x / 8)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (c2CrossedLower_limit n x) (c2FullPairing_limit n x) ?_ ?_
  · exact Eventually.of_forall fun k => (c2OccupationLower_bounds n k _ x).1
  · exact Eventually.of_forall fun k => (c2OccupationLower_bounds n k _ x).2

/-- Same ridge probe and threshold as #131, with independently selectable
cutoff and any rigorous enclosure of the signed multiple occupation. -/
def C2OccupationRidgeTest (odd : Bool) (n : ℕ) (r : ℝ) : Prop :=
  let v := ridgeHankelProbe canonicalCompletedNativeLogDerivativeMoment odd.toNat n r
  let x := ridgeParityInput odd v
  ∃ᶠ k : ℕ in atTop, ∃ M : ℕ, ∃ B : ℝ,
    |c2OccupationMultiple (n+1) k M x| ≤ B ∧
      -(r*(v ⬝ᵥ v))/2 ≤ c2OccupationSimple (n+1) k M x - B

theorem c2RidgeTest_implies_occupation (odd : Bool) (n : ℕ) (r : ℝ)
    (h : C2RidgeTest odd n r) : C2OccupationRidgeTest odd n r := by
  unfold C2RidgeTest at h
  unfold C2OccupationRidgeTest
  apply h.mono
  intro k hk
  obtain ⟨M, hM⟩ := hk
  refine ⟨M, _, le_rfl, ?_⟩
  exact hM.trans (c2OccupationLower_bounds (n+1) k M _).1

theorem c2OccupationRidgeTest_implies_regularized_sign (odd : Bool) (n : ℕ) (r : ℝ)
    (ht : C2OccupationRidgeTest odd n r) :
    let v := ridgeHankelProbe canonicalCompletedNativeLogDerivativeMoment odd.toNat n r
    0 ≤ v ⬝ᵥ (momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment
      odd.toNat (n+1) *ᵥ v) + r * (v ⬝ᵥ v) := by
  let v := ridgeHankelProbe canonicalCompletedNativeLogDerivativeMoment odd.toNat n r
  let x := ridgeParityInput odd v
  have lb : -(r * (v ⬝ᵥ v)) / 2 ≤ nativeSourceFiniteBoundaryEnergy (2*(n+1)) x / 8 := by
    by_contra! bad
    unfold C2OccupationRidgeTest at ht
    obtain ⟨k, ⟨M, B, hB, hm⟩, hk⟩ := (ht.and_eventually
      ((c2FullPairing_limit (n+1) x).eventually (Iio_mem_nhds bad))).exists
    change c2FullPairing (n+1) k x < -(r * (v ⬝ᵥ v)) / 2 at hk
    have lo : c2OccupationSimple (n+1) k M x - B ≤
        c2OccupationLower (n+1) k M x := by
      unfold c2OccupationLower occupationLower
      linarith
    exact hk.not_ge (hm.trans (lo.trans (c2OccupationLower_bounds (n+1) k M x).2))
  unfold x at lb
  rw [ridgeParity_energy] at lb
  change 0 ≤ v ⬝ᵥ (momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment
    odd.toNat (n+1) *ᵥ v) + r * (v ⬝ᵥ v)
  linarith

/-- Full family of occupation tests is another equivalent gate for the
physical budget. The tests are still obligations on the original source. -/
theorem c2OccupationRidgeTests_iff_physical :
    (∀ odd n r, 0 < r → C2OccupationRidgeTest odd n r) ↔ HasNativeRidgeReturnBudget := by
  constructor
  · intro budget
    rw [ridgeReturnBudget_iff_canonicalHankelPair_posDef]
    have sector (odd : Bool) : ∀ n, (momentHankelPrefix
        canonicalCompletedNativeLogDerivativeMoment odd.toNat n).PosDef :=
      momentHankelPrefix_posDef_of_all_posSemidef_of_noFiniteMomentRelationAt _ _
        (hankel_psd_of_ridge_tests _ _ fun n r hr =>
          c2OccupationRidgeTest_implies_regularized_sign odd n r (budget odd n r hr))
        (noFiniteMomentRelationAt_of_noFiniteMomentRelation
          canonicalCompletedNativeLogDerivativeMoment_noFiniteMomentRelation _)
    have even (n : ℕ) : momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment 0 n =
        hankelGram canonicalCompletedNativeLogDerivativeMoment n := by
      ext i j
      simp [momentHankelPrefix, hankelGram]
    have oddEq (n : ℕ) : momentHankelPrefix canonicalCompletedNativeLogDerivativeMoment 1 n =
        shiftedHankel canonicalCompletedNativeLogDerivativeMoment n := by
      ext i j
      simp [momentHankelPrefix, shiftedHankel, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
    exact ⟨by simpa [even] using sector false, by simpa [oddEq] using sector true⟩
  · intro budget odd n r hr
    exact c2RidgeTest_implies_occupation odd n r (c2RidgeTests_iff_physical.mpr budget odd n r hr)

/-- Reuse the established low-order transport without assuming higher signs. -/
theorem c2OccupationRidgeTests_from_three_iff_physical :
    (∀ odd n r, 2 ≤ n → 0 < r → C2OccupationRidgeTest odd n r) ↔
      HasNativeRidgeReturnBudget := by
  rw [← c2OccupationRidgeTests_iff_physical]
  constructor
  · intro higher odd n r hr
    by_cases hn : 2 ≤ n
    · exact higher odd n r hn hr
    apply c2RidgeTest_implies_occupation
    unfold C2RidgeTest
    apply Eventually.frequently
    filter_upwards [c2CrossedLower_first_two odd n (by omega) r] with k hk
    refine ⟨nativeSourceC2TailCutoff (n+1) k, ?_⟩
    have hv : 0 ≤ (ridgeHankelProbe canonicalCompletedNativeLogDerivativeMoment odd.toNat n r) ⬝ᵥ
        (ridgeHankelProbe canonicalCompletedNativeLogDerivativeMoment odd.toNat n r) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact le_trans (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hr.le hv))
      (by norm_num)) hk.le
  · exact fun allTests odd n r _ hr => allTests odd n r hr

end
end CarrySelfAdjointOperator
