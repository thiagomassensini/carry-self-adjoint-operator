import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Complete readout, occupation and cutoff transport

The ledger is scalar only after the readout. Its transport laws do not
assert that an arbitrary material source satisfies the contraction hypothesis.
-/

namespace CarrySelfAdjointOperator
noncomputable section
set_option autoImplicit false

/-- A quartic occupation readout; coefficients may have either sign. -/
def occupationQuartic (c0 c1 c2 c3 c4 t : ℝ) : ℝ :=
  c0 + c1*t + c2*t^2 + c3*t^3 + c4*t^4

/-- The second derivative polynomial, written coefficientwise. -/
def occupationCurvature (c2 c3 c4 t : ℝ) : ℝ :=
  2*c2 + 6*c3*t + 12*c4*t^2

theorem occupationQuartic_recombine (c0 c1 c2 c3 c4 : ℝ) :
    occupationQuartic c0 c1 c2 c3 c4 1 = (c0+c1)+(c2+c3+c4) := by
  simp [occupationQuartic]
  ring

/-- Exact two-node quadrature of the multiple-occupation remainder. -/
theorem occupationCurvature_readout (c2 c3 c4 : ℝ) :
    c2+c3+c4 = occupationCurvature c2 c3 c4 0 / 6 +
      occupationCurvature c2 c3 c4 (1/2) / 3 := by
  unfold occupationCurvature
  ring

theorem occupationCurvature_bound (c2 c3 c4 : ℝ) :
    |c2+c3+c4| ≤ |occupationCurvature c2 c3 c4 0| / 6 +
      |occupationCurvature c2 c3 c4 (1/2)| / 3 := by
  rw [occupationCurvature_readout]
  calc
    |occupationCurvature c2 c3 c4 0 / 6 +
      occupationCurvature c2 c3 c4 (1/2) / 3| ≤
      |occupationCurvature c2 c3 c4 0 / 6| +
      |occupationCurvature c2 c3 c4 (1/2) / 3| := abs_add_le _ _
    _ = _ := by rw [abs_div, abs_div]; norm_num

/-- The coefficient update associated to (1-t) times a cubic. -/
theorem occupationQuartic_flux (c0 c1 c2 c3 c4 e0 e1 e2 e3 t : ℝ) :
    occupationQuartic (c0+e0) (c1+e1-e0) (c2+e2-e1) (c3+e3-e2) (c4-e3) t -
      occupationQuartic c0 c1 c2 c3 c4 t =
      (1-t)*(e0+e1*t+e2*t^2+e3*t^3) := by
  unfold occupationQuartic
  ring

theorem occupationQuartic_flux_sectors (c0 c1 c2 c3 c4 e0 e1 e2 e3 : ℝ) :
    (c0+e0)+(c1+e1-e0) = (c0+c1)+e1 ∧
      (c2+e2-e1)+(c3+e3-e2)+(c4-e3) = (c2+c3+c4)-e1 := by
  constructor <;> ring

/-- Orientation margin irrespective of which sign is to be certified. -/
def occupationMargin (m u : ℝ) : ℝ := |m|-|u|

/-- One-sided version for the physical nonnegative-energy target. -/
def occupationLower (m u : ℝ) : ℝ := m-|u|

theorem occupationLower_le_full (m u : ℝ) :
    occupationLower m u ≤ m+u := by
  unfold occupationLower
  linarith [neg_abs_le u]

theorem occupationMargin_sign (m u : ℝ) (h : 0 < occupationMargin m u) :
    (0 < m → 0 < m+u) ∧ (m < 0 → m+u < 0) := by
  unfold occupationMargin at h
  constructor
  · intro hm
    rw [abs_of_pos hm] at h
    linarith [neg_abs_le u]
  · intro hm
    rw [abs_of_neg hm] at h
    linarith [le_abs_self u]

theorem occupation_transport_abs (u a : ℝ) (ha : a ≤ 1) :
    |u-a*u| = (1-a)*|u| := by
  rw [show u-a*u = (1-a)*u by ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr ha)]

theorem occupationMargin_transport (m u a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) :
    occupationMargin m u ≤ occupationMargin (m+a*u) (u-a*u) := by
  unfold occupationMargin
  rw [occupation_transport_abs u a hb]
  have h := abs_add_le (m+a*u) (-(a*u))
  rw [show m+a*u+ -(a*u) = m by ring, abs_neg, abs_mul, abs_of_nonneg ha] at h
  linarith

theorem occupationLower_transport (m u a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) :
    occupationLower m u ≤ occupationLower (m+a*u) (u-a*u) := by
  unfold occupationLower
  rw [occupation_transport_abs u a hb]
  have h := mul_nonneg ha (show 0 ≤ u+|u| by linarith [neg_abs_le u])
  linarith

/-- Uniform transfer implies geometric decay, conditional on every step. -/
theorem occupation_geometric_decay (u a : ℕ → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (ha : ∀ k, 1-q ≤ a k) (hb : ∀ k, a k ≤ 1)
    (ht : ∀ k, u (k+1) = u k-a k*u k) (k : ℕ) :
    |u k| ≤ q^k*|u 0| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ht, occupation_transport_abs _ _ (hb k), pow_succ]
    calc
      (1-a k)*|u k| ≤ q*|u k| :=
        mul_le_mul_of_nonneg_right (by linarith [ha k]) (abs_nonneg _)
      _ ≤ q*(q^k*|u 0|) := mul_le_mul_of_nonneg_left ih hq
      _ = q^k*q*|u 0| := by ring

/-- Invariance alone does not imply margin conservation. -/
theorem occupation_invariance_not_contraction :
    ∃ m u e : ℝ, m+u = (m+e)+(u-e) ∧
      0 < occupationMargin m u ∧
      occupationMargin (m+e) (u-e) < occupationMargin m u := by
  refine ⟨2, 1, -1, ?_⟩
  norm_num [occupationMargin]

end
end CarrySelfAdjointOperator
