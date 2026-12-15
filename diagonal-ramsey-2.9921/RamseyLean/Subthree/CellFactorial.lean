import Subthree.ConditionedMoments

/-! For a unit primitive pair test the factorial estimate absorbs all dependence on the cell mass. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Cells
variable {W I J : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b c M : ℝ}

lemma factorial_cap {v P : ℝ} (hM : 0 ≤ M) (hP : 0 < P)
    (he : ∀ᶠ s : ℕ in atTop, P^2 * (((2*s).factorial:ℝ) * v^(2*s)) ≤
      (M * (↑(2*s) : ℝ))^(2*s)) :
    v^2 ≤ exp 1 * (8*M^2) := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop (P^2)⁻¹)
  obtain ⟨s,hs,hb,hf⟩ := ((eventually_gt_atTop (0:ℕ)).and (ht.and he)).exists
  have hh : ((2*s).factorial:ℝ)^1 * v^(2*s) ≤ (8*M^2*(s:ℝ)^2)^s := by
    rw [pow_one]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hP)
    apply hf.trans
    rw [show 8*M^2*(s:ℝ)^2 = 2*(M * (↑(2*s) : ℝ))^2 by push_cast; ring,
      mul_pow (2:ℝ),← pow_mul,← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by
      rw [mul_comm,← inv_le_iff_one_le_mul₀ (sq_pos_of_pos hP)]
      exact hb)
  have hle := factorial_root hs (by positivity) hh
  rw [mul_one,pow_one,← mul_assoc,mul_comm _ ((s:ℝ)^2)] at hle
  exact le_of_mul_le_mul_left hle (by positivity)


end Cells

end Subthree.Frob
