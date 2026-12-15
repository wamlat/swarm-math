import Subthree.PredictAnswer

/-! Bound the predictable energy of any regular response directly from the operator, exponential row estimate and information cost. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {n A B K ε t r : ℝ}

variable {R : W → V → ℝ} {f : V → ℝ}

namespace Partition
open Observe
variable [DecidableEq W] {z w : W → W} {v : Vec I} {C d a : ℝ}

variable {p H : ℝ} {X : W → W → ℝ}

open Ent.Normal
variable {y : V → Vec I}

theorem energy_bound (h : Weighted.ExpRows μ (Weighted.gram ν R r) a H)
    (hop : Weighted.Op μ ν R p) (hp : 0 < p) (ha : 0 < a) (hh : 0 < H) (hr : 0 < r)
    (hy : Fit ν y n A B) (z : W → W) :
    (energy μ (answer ν (Weighted.flip R) y) z)^2 ≤
      p * (r * ((log H + info μ z)/a)) * (B/n^2) := by
  rw [energy,smooth_answer,answer_energy]
  let T := normal μ (smooth μ z R)
  apply (square_cs ν T (fun j k => ⟪y j,y k⟫^2)).trans
  have ht := normal_bound h hop hp ha hh hr z
  have hm : 0 ≤ ν.avg (fun j k => T j k ^ 2) := by
    rw [Weights.avg_rows]; exact ν.mean_nonneg fun _ => ν.mean_nonneg fun _ => sq_nonneg _
  apply mul_le_mul ht _ _ (hm.trans ht)
  · simp only [← pow_mul]
    exact (le_div_iff₀' (sq_pos_of_pos hy.power)).mpr hy.fourth
  · rw [Weights.avg_rows]; exact ν.mean_nonneg fun _ => ν.mean_nonneg fun _ => sq_nonneg _


end Partition

end Quad
end Subthree.Frob
