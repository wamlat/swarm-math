import Subthree.SmoothedOperator

/-! Predicting the matrix response on a partition is the same as smoothing the rectangular input on that partition. -/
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

lemma smooth_answer (μ : Weights W) (ν : Weights V) (R : W → V → ℝ) (z : W → W)
    (y : V → Vec I) :
    guess μ z (answer ν (Weighted.flip R) y) =
      answer ν (Weighted.flip (smooth μ z R)) y := by
  funext i
  ext u v
  simp only [guess,average,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,answer,
    Matrix.neg_apply,cov_entry,Weighted.flip,smooth,mul_neg,sum_neg_distrib,
    ← Weights.mean_right]
  congr 1
  exact (law μ z i).mean_comm ν (fun j k => R j k * (y k u () * y k v ()))

omit [DecidableEq W] in
lemma answer_energy (μ : Weights W) (ν : Weights V) (R : W → V → ℝ) (y : V → Vec I) :
    μ.mean (fun i => ‖answer ν (Weighted.flip R) y i‖^2) =
      ν.avg (fun j k => normal μ R j k * ⟪y j,y k⟫^2) := by
  have he := gram_pair ν μ (Weighted.flip R) y y 1
  simpa only [real_inner_self_eq_norm_sq,Weighted.gram,inv_one,one_mul,normal,
    show Weighted.flip (Weighted.flip R) = R from rfl] using he.symm

omit [DecidableEq W] in
lemma square_cs (μ : Weights W) (F G : W → W → ℝ) :
    μ.avg (fun i j => F i j * G i j)^2 ≤
      μ.avg (fun i j => F i j ^ 2) * μ.avg (fun i j => G i j ^ 2) := by
  have hu := norm_inner_le_norm (𝕜 := ℝ) (encode μ μ F) (encode μ μ G)
  have hv := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [Real.norm_eq_abs,sq_abs,mul_pow,encode_inner,encode_norm,encode_norm] at hv
  simpa only [Mixed.err,Weights.avg_rows] using hv


end Partition

end Quad
end Subthree.Frob
