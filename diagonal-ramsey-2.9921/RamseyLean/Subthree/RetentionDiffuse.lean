import Subthree.RetentionJoined

/-! The direct sum is diffuse, via the norms of signed row averages. Thus one hierarchy works in both blocks. -/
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

lemma weighted_zero (h : HasMoments μ x) (hd : Diffuse μ x) (f : Mask W) :
    Ultra.image (h.weighted f) = 0 :=
  (inner_self_eq_zero (𝕜 := ℝ)).mp ((h.zero_iff _).mp (hd (h.weighted f)) f)

lemma joined_weighted (hy : HasMoments μ y) (hz : HasMoments μ z) (f : Mask W) :
    ‖Ultra.image ((joined_moments hy hz).weighted f)‖^2 =
      ‖Ultra.image (hy.weighted f)‖^2 + ‖Ultra.image (hz.weighted f)‖^2 := by
  apply tendsto_nhds_unique ((image_norm _).pow 2)
  apply (((image_norm (hy.weighted f)).pow 2).add ((image_norm (hz.weighted f)).pow 2)).congr'
  apply Eventually.of_forall
  intro i
  change ‖moment (μ i) (y i) (f.f i)‖^2 + ‖moment (μ i) (z i) (f.f i)‖^2 =
    ‖moment (μ i) (joined y z i) (f.f i)‖^2
  simp only [moment_square,joined,stacked_kernel,mul_add,Weights.avg_add]

theorem joined_diffuse (hy : HasMoments μ y) (hz : HasMoments μ z)
    (hd : Diffuse μ y) (he : Diffuse μ z) : Diffuse μ (joined y z) := by
  intro u
  apply ((joined_moments hy hz).zero_iff u).mpr
  intro f
  have ha := joined_weighted hy hz f
  rw [weighted_zero hy hd,weighted_zero hz he,norm_zero,norm_zero] at ha
  have h0 := norm_eq_zero.mp (sq_zero (ha.trans_le (by norm_num)))
  rw [h0,inner_zero_right]

theorem joined_partitions (hy : HasMoments μ y) (hz : HasMoments μ z)
    (hd : Diffuse μ y) (he : Diffuse μ z) (hu : Growth μ y 1) (hv : Growth μ z 1)
    (P : Level W) :
    ∃ L : ℕ → Level W, (∀ l, (L l).Finer P) ∧ Wick.Gaussian (joined_moments hy hz) L :=
  Wick.subgaussian (joined_moments hy hz) (joined_diffuse hy hz hd he)
    (joined_growth hy hz hu hv) P

end Subthree.Frob.Residual.Retain
