import CarrySelfAdjointOperator.CompletedNativeC2ExactTailConvergence
import CarrySelfAdjointOperator.CompletedNativeC2LegEnvelopeTransport

/-!
# A signed C2 lower bound with a tail-tail remainder

Both mixed pairings are evaluated before the one-sided estimate.
All four vectors lie in the original carrier. No Hankel sign is assumed.
-/

namespace CarrySelfAdjointOperator
noncomputable section
open scoped InnerProductSpace
open Filter Topology ChiralReturn CPFormal.Analytic.Cp
set_option autoImplicit false

/-- Keep the centre and both legs, add the two signed crosses, then charge
only the product of the two omitted vector norms. -/
def c2CrossedLower (n k M : ℕ) (x : Fin (2*n) → ℂ) : ℝ :=
  nativeSourceC2CentralLegReadout n k M x +
    (inner ℂ (nativeSourceC2ApproxValue n k M x) (nativeSourceC2CompanionTail n k M x)).im +
    (inner ℂ (nativeSourceC2ValueTail n k M x) (nativeSourceC2ApproxCompanion n k M x)).im -
    ‖nativeSourceC2ValueTail n k M x‖ * ‖nativeSourceC2CompanionTail n k M x‖

/-- Full mixed pairing at radius one on the radial grid. -/
def c2FullPairing (n k : ℕ) (x : Fin (2*n) → ℂ) : ℝ :=
  (inner ℂ (sourceValue k (nativeSourceChiralJetInput n k x) 1)
    (sourceCompanion k (nativeSourceChiralJetInput n k x) 1)).im

theorem c2CrossedLower_exact (n k M : ℕ) (x : Fin (2*n) → ℂ) :
    c2FullPairing n k x - c2CrossedLower n k M x =
      (inner ℂ (nativeSourceC2ValueTail n k M x) (nativeSourceC2CompanionTail n k M x)).im +
      ‖nativeSourceC2ValueTail n k M x‖ * ‖nativeSourceC2CompanionTail n k M x‖ := by
  have h := c2CarrierInner_approximation_expansion
    (nativeSourceC2ApproxValue n k M x) (nativeSourceC2ApproxCompanion n k M x)
    (nativeSourceC2ValueTail n k M x) (nativeSourceC2CompanionTail n k M x)
  have hv : nativeSourceC2ApproxValue n k M x + nativeSourceC2ValueTail n k M x =
      sourceValue k (nativeSourceChiralJetInput n k x) 1 := by
    unfold nativeSourceC2ValueTail
    abel
  have hc : nativeSourceC2ApproxCompanion n k M x + nativeSourceC2CompanionTail n k M x =
      sourceCompanion k (nativeSourceChiralJetInput n k x) 1 := by
    unfold nativeSourceC2CompanionTail
    abel
  rw [hv, hc] at h
  have hh := nativeSourceC2ApproxDefect_eq_centralLegReadout n k M x
  unfold c2CarrierDefect at hh
  unfold c2FullPairing c2CrossedLower
  rw [h]
  simp only [Complex.add_im]
  linarith

private theorem im_bound (a b : CanonicalCompletedNativeChiralCauchyCarrier) :
    |(inner ℂ a b).im| ≤ ‖a‖ * ‖b‖ :=
  (Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)

/-- Improvement over taking absolute values on both mixed channels. -/
theorem c2CrossedLower_dominates (n k M : ℕ) (x : Fin (2*n) → ℂ) :
    nativeSourceC2CentralLegReadout n k M x - nativeSourceC2TailError n k M x / 2 ≤
      c2CrossedLower n k M x := by
  have h := (abs_le.mp (im_bound (nativeSourceC2ApproxValue n k M x)
    (nativeSourceC2CompanionTail n k M x))).1
  have g := (abs_le.mp (im_bound (nativeSourceC2ValueTail n k M x)
    (nativeSourceC2ApproxCompanion n k M x))).1
  unfold c2CrossedLower nativeSourceC2TailError
  linarith

theorem c2CrossedLower_bounds (n k M : ℕ) (x : Fin (2*n) → ℂ) :
    0 ≤ c2FullPairing n k x - c2CrossedLower n k M x ∧
    c2FullPairing n k x - c2CrossedLower n k M x ≤
      2 * ‖nativeSourceC2ValueTail n k M x‖ * ‖nativeSourceC2CompanionTail n k M x‖ := by
  rw [c2CrossedLower_exact]
  obtain ⟨lo, hi⟩ := abs_le.mp (im_bound (nativeSourceC2ValueTail n k M x)
    (nativeSourceC2CompanionTail n k M x))
  constructor <;> linarith

/-- The exact pairing, with no C2 truncation, converges to E/8. -/
theorem c2FullPairing_limit (n : ℕ) (x : Fin (2*n) → ℂ) :
    Tendsto (fun k => c2FullPairing n k x) atTop
      (𝓝 (nativeSourceFiniteBoundaryEnergy (2*n) x / 8)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ‖x‖^2 + 1 := by positivity
  filter_upwards [rawGamma_chiralJetInput_eventually_energy_control n
    (ε / (‖x‖^2 + 1)) (div_pos hε hp),
    canonicalCompletedNativeRadialProjectiveChiral_eventually_regular (2*n)] with k hk reg
  have eq := nativeSourceC2CompleteDefect_eq_gammaCorrectionGap n k 0 x
    (fun i => (reg i).1) (fun i => (reg i).2.2)
  change -2 * c2FullPairing n k x = nativeSourceGammaCorrectionGap n k x at eq
  unfold nativeSourceGammaCorrectionGap at eq
  have hsmall : ε / (‖x‖^2 + 1) * ‖x‖^2 < ε := by
    calc
      _ < ε / (‖x‖^2 + 1) * (‖x‖^2 + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (div_pos hε hp)
      _ = ε := div_mul_cancel₀ ε hp.ne'
  have hx := hk x
  dsimp only at hx
  obtain ⟨lo, hi⟩ := abs_le.mp hx
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem c2CrossedLower_limit (n : ℕ) (x : Fin (2*n) → ℂ) :
    Tendsto (fun k => c2CrossedLower n k (nativeSourceC2TailCutoff n k) x)
      atTop (𝓝 (nativeSourceFiniteBoundaryEnergy (2*n) x / 8)) := by
  have zero : Tendsto (fun k => nativeSourceC2TailBudget k * ‖x‖^2) atTop (𝓝 0) := by
    simpa using nativeSourceC2TailBudget_tendsto_zero.mul_const (‖x‖^2)
  have gap : Tendsto (fun k => c2FullPairing n k x -
      c2CrossedLower n k (nativeSourceC2TailCutoff n k) x) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds zero
      (Eventually.of_forall fun k => (c2CrossedLower_bounds n k _ x).1) ?_
    filter_upwards [nativeSourceC2TailError_eventually_bounded_by_budget n] with k hk
    apply le_trans (c2CrossedLower_bounds n k _ x).2
    apply le_trans _ (hk x)
    unfold nativeSourceC2TailError
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact le_add_of_nonneg_left (by positivity)
  simpa using (c2FullPairing_limit n x).sub gap

end
end CarrySelfAdjointOperator
