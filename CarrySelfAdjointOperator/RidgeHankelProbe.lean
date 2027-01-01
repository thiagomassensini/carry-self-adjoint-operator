import CarrySelfAdjointOperator.AllPrefixPSDNonrecurrence

/-!
# One regularized test per Hankel extension

The direction uses only the old prefix and the coupling column. The last
diagonal is read only in the test. No inverse at zero ridge is required.
-/

namespace CarrySelfAdjointOperator
noncomputable section
open scoped Matrix Topology
open Filter
set_option autoImplicit false

/-- Unit last coordinate, old coordinates solving the regularized system. -/
def ridgeHankelProbe (h : ℕ → ℝ) (s n : ℕ) (r : ℝ) : Fin (n+1) → ℝ :=
  let D := momentHankelPrefix h s n + r • (1 : Matrix (Fin n) (Fin n) ℝ)
  let b : Fin n → ℝ := fun i => h (s + i.val + n)
  Fin.snoc (α := fun _ => ℝ) (-(D⁻¹ *ᵥ b)) 1

private theorem ridge_step (h : ℕ → ℝ) (s n : ℕ)
    (old : (momentHankelPrefix h s n).PosSemidef)
    (r : ℝ) (hr : 0 < r)
    (test : let v := ridgeHankelProbe h s n r
            0 ≤ v ⬝ᵥ (momentHankelPrefix h s (n+1) *ᵥ v) + r * (v ⬝ᵥ v))
    (x : Fin (n+1) → ℝ) :
    0 ≤ x ⬝ᵥ (momentHankelPrefix h s (n+1) *ᵥ x) + r * (x ⬝ᵥ x) := by
  let D := momentHankelPrefix h s n + r • (1 : Matrix (Fin n) (Fin n) ℝ)
  let M := momentHankelPrefix h s (n+1) + r • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
  let b : Fin n → ℝ := fun i => h (s + i.val + n)
  let v := ridgeHankelProbe h s n r
  have pd : D.PosDef := by
    unfold D
    rw [add_comm]
    exact (Matrix.PosDef.one.smul hr).add_posSemidef old
  have mv (y : Fin (n+1) → ℝ) (i : Fin n) :
      (M *ᵥ y) i.castSucc =
        (D *ᵥ (fun j => y (Fin.castSucc j))) i + b i * y (Fin.last n) := by
    simp only [M, D, Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_castSucc]
    simp [momentHankelPrefix, b, Matrix.one_apply]
  have hv (i : Fin n) : (M *ᵥ v) i.castSucc = 0 := by
    rw [mv]
    have e : (fun j : Fin n => v j.castSucc) = -(D⁻¹ *ᵥ b) := by
      funext j
      exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ j
    have last : v (Fin.last n) = 1 := Fin.snoc_last (α := fun _ => ℝ) _ _
    rw [e, last, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr pd.det_pos.ne'), Matrix.one_mulVec]
    simp
  let t := x (Fin.last n)
  let w := x - t • v
  have hw : w (Fin.last n) = 0 := by
    have last : v (Fin.last n) = 1 := Fin.snoc_last (α := fun _ => ℝ) _ _
    simp [w, t, last]
  have hx : w ⬝ᵥ (M *ᵥ v) = 0 := by
    rw [dotProduct, Fin.sum_univ_castSucc]
    simp [hv, hw]
  have hy : v ⬝ᵥ (M *ᵥ w) = 0 := by
    have sym : Mᵀ = M := by
      simp [M, (momentHankelPrefix_isSymm h s (n+1)).eq]
    have eq : v ᵥ* M = M *ᵥ v := by
      rw [← Matrix.mulVec_transpose, sym]
    rw [Matrix.dotProduct_mulVec, eq, dotProduct_comm]
    exact hx
  have ww : 0 ≤ w ⬝ᵥ (M *ᵥ w) := by
    have pos := pd.posSemidef.dotProduct_mulVec_nonneg (fun j : Fin n => w j.castSucc)
    rw [dotProduct, Fin.sum_univ_castSucc]
    simp only [hw, zero_mul, add_zero, mv, mul_zero]
    simpa [dotProduct] using pos
  have vv : 0 ≤ v ⬝ᵥ (M *ᵥ v) := by
    simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact test
  have total : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
    have dec : x = w + t • v := (sub_add_cancel x (t • v)).symm
    rw [dec]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hx, hy,
      mul_zero, add_zero, zero_add]
    nlinarith [mul_nonneg (sq_nonneg t) vv]
  simpa only [M, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul] using total

/-- It suffices to test a single direction for each size and positive ridge. -/
theorem hankel_psd_of_ridge_tests (h : ℕ → ℝ) (s : ℕ)
    (tests : ∀ n (r : ℝ), 0 < r →
      let v := ridgeHankelProbe h s n r
      0 ≤ v ⬝ᵥ (momentHankelPrefix h s (n+1) *ᵥ v) + r * (v ⬝ᵥ v)) :
    ∀ n, (momentHankelPrefix h s n).PosSemidef := by
  intro n
  induction n with
  | zero =>
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (momentHankelPrefix_isSymm h s 0))
    intro x
    simp [dotProduct]
  | succ n ih =>
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (momentHankelPrefix_isSymm h s (n+1)))
    intro x
    simp only [star_trivial]
    have bound (r : ℝ) (hr : 0 < r) := ridge_step h s n ih r hr (tests n r hr) x
    have lim : Tendsto (fun r : ℝ => x ⬝ᵥ (momentHankelPrefix h s (n+1) *ᵥ x) +
        r * (x ⬝ᵥ x)) (𝓝[>] 0) (𝓝 (x ⬝ᵥ (momentHankelPrefix h s (n+1) *ᵥ x))) := by
      simpa using ((tendsto_const_nhds (x := x ⬝ᵥ (momentHankelPrefix h s (n+1) *ᵥ x))).add
        ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const (x ⬝ᵥ x)))
    exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun r hr => bound r hr)

end
end CarrySelfAdjointOperator
