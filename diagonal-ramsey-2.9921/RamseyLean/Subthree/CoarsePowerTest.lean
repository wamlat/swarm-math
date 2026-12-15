import Subthree.CoarseDescent

/-! For each positive even output order it suffices to control one fixed input moment. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
namespace Sections
open Ent (action)
variable {p q : ℕ} {D H a : ℝ} {L : W → V → ℝ} {f g : V → ℝ}

lemma weight_le (p : ℕ) (x : ℝ) : weight p x ≤ 1 + 2*x^(order p) := by
  unfold weight
  have hn := (order_even p).pow_nonneg x
  rcases le_total |x| 1 with ht|ht
  · have he := pow_le_one₀ (abs_nonneg _) ht (n := 2)
    rw [sq_abs] at he
    linarith only [hn,he]
  have he := pow_le_pow_right₀ ht (order_two p)
  rw [sq_abs,(order_even p).pow_abs] at he
  linarith only [hn,he]

lemma scale_le (ν : Weights V) (p : ℕ) (f : V → ℝ) :
    scale ν p f ≤ 1 + ν.mean (fun v => f v ^ order p) := by
  have hn := ν.mean_nonneg (fun v => (order_even p).pow_nonneg (f v))
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,(ν.mean_mono (fun v => weight_le p (f v))).trans ?_⟩
  rw [Weights.mean_add,Weights.mean_const,Weights.mean_scale]
  nlinarith

theorem transfer (ht : Weighted.Tests μ ν L a H) (ho : Weighted.Op μ ν L b)
    (ha : 0 < a) (hb : 0 ≤ b) (hp : 1 ≤ p) (he : Even p) (f : V → ℝ) :
    μ.mean (fun i => (action ν L f i)^p) ≤
      transferCost a b H p * (1 + ν.mean (fun v => f v ^ order p)) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (∑ v, |f v|) (by norm_num : (1:ℝ) < 2)
  have hf (v : V) : |f v| ≤ 2^k :=
    (single_le_sum (f := fun w => |f w|) (fun _ _ => abs_nonneg _) (mem_univ v)).trans hk.le
  exact (by_stage ht ho ha hb hp he k f hf).trans (mul_le_mul_of_nonneg_left
    (scale_le ν p f) transfer_nn)

end Sections

end Subthree.Frob.Residual.Retain
