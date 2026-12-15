import Subthree.RetentionTransferLimit

/-! Even moment control for the direct sum of the two normalized row arrays. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Cells
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K W V : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {p q i : ℕ} {n : ℕ → ℕ} {C b ε δ : ℝ}
  {x : ∀ i, W i → Vec (K i)} {Z : Event W → Seq (Cols K)} {L : ℕ → Level W}
open Localize (stacked stacked_kernel)
open Ent.Normal (pairVec pair_inner pair_norm)
variable {y : ∀ i, W i → Vec (I i)} {z : ∀ i, W i → Vec (J i)}

def joined (y : ∀ i, W i → Vec (I i)) (z : ∀ i, W i → Vec (J i)) :=
  fun i => stacked (y i) (z i)

lemma joined_bound (μ : ∀ i, Weights (W i)) (y : ∀ i, W i → Vec (I i))
    (z : ∀ i, W i → Vec (J i)) (s i : ℕ) :
    gramMoment (μ i) (joined y z i) (2*s) ≤
      4^s * (gramMoment (μ i) (y i) (2*s) + gramMoment (μ i) (z i) (2*s)) := by
  unfold gramMoment
  rw [← Weights.avg_add,← Weights.avg_scale]
  apply Weights.avg_mono
  intro v w
  rw [joined,stacked_kernel]
  have he : Even (2*s) := ⟨s,two_mul _⟩
  apply he.add_pow_le.trans
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (he.pow_nonneg _) (he.pow_nonneg _))
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)

theorem joined_moments (hy : HasMoments μ y) (hz : HasMoments μ z) :
    HasMoments μ (joined y z) := by
  intro s
  apply (of_limit (((hy s).converges.add (hz s).converges).const_mul (4^s))).mono
  apply Eventually.of_forall
  intro i
  rw [abs_of_nonneg (by rw [← power_square]; exact sq_nonneg _)]
  exact joined_bound μ y z s i

theorem joined_growth (hy : HasMoments μ y) (hz : HasMoments μ z)
    (hu : Growth μ y 1) (hv : Growth μ z 1) : Growth μ (joined y z) 1 := by
  obtain ⟨c,hc,h₁⟩ := hu
  obtain ⟨d,hd,h₂⟩ := hv
  refine ⟨4*(c+d),by positivity,?_⟩
  filter_upwards [h₁,h₂,eventually_gt_atTop 0] with s hs ht hsp
  apply (le_of_tendsto_of_tendsto' ((joined_moments hy hz s).converges)
    (((hy s).converges.add (hz s).converges).const_mul (4^s)) (joined_bound μ y z s)).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hs ht) (by positivity : 0 ≤ (4:ℝ)^s)).trans
  apply (mul_le_mul_of_nonneg_left (pow_add_pow_le (by positivity) (by positivity) hsp.ne')
    (by positivity : 0 ≤ (4:ℝ)^s)).trans_eq
  rw [← mul_pow,← add_mul,mul_assoc]

end Subthree.Frob.Residual.Retain
