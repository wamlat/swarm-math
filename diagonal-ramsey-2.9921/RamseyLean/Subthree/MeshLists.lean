import Subthree.IndicatorMesh

/-! Every level of the mesh is itself a list. Its rarity, length
and moment constants grow at most linearly with the mesh size. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Observe
namespace Padded

variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {n k m : ℕ} {C D : ℝ}

variable {A : Matrix I J ℝ} {d : ℕ} {f : W → I → ℝ}
open Ultra
variable (hf : Family μ f n k C)
include hf

lemma rounded_family (m : ℕ) : Family μ (fun w l => rounded m (f w l)) n k C := by
  apply dominated hf
  intro w l
  have h := rounded_estimate m (hf.nonneg w l) (hf.one w l)
  exact ⟨h.1,h.2.1⟩

lemma bit_family (m : ℕ) (j : Fin (m+1)) :
    Family μ (fun w l => bit m j (f w l)) n ((m+1)*k) (((m+1:ℕ):ℝ)*C) := by
  have hc := hf.constant
  have hk := hf.width
  have hb (w l) := bit_bound m j (hf.nonneg w l)
  have hn (w l) : 0 ≤ bit m j (f w l) := by rcases bit_values m j (f w l) with h|h <;> simp [h]
  refine ⟨hf.power,by positivity,by positivity,
    hf.size.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left k (Nat.succ_pos m))),
    hn,?_,?_,?_,?_⟩
  · intro w l
    rcases bit_values m j (f w l) with h|h <;> simp [h]
  · intro l
    apply (μ.mean_mono (fun w => hb w l)).trans
    rw [Weights.mean_scale,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hf.rare l) (by positivity)
  · intro w
    apply (sum_le_sum fun l _ => hb w l).trans
    rw [← mul_sum,Nat.mul_assoc,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (hf.length w) (by positivity)
  intro S hs p hp
  have h (w : W) : partialSum (fun w l => bit m j (f w l)) S w ≤
      ((m+1:ℕ):ℝ)*partialSum f S w := by
    rw [partialSum,partialSum,mul_sum]
    exact sum_le_sum fun l _ => hb w l
  apply (μ.mean_mono fun w => pow_le_pow_left₀ (ps_nn hn S w) (h w) p).trans
  simp_rw [mul_pow ((m+1:ℕ):ℝ)]
  rw [Weights.mean_scale,mul_assoc,mul_pow]
  exact mul_le_mul_of_nonneg_left (hf.tails S hs p hp) (by positivity)

end Padded
end Subthree.Frob
