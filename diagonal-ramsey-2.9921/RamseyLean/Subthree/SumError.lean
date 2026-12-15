import Subthree.RayReplacement

/-! Finite sums of errors in a normed space and a three-term estimate for the full response. -/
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

open Ent.Normal
variable [DecidableEq I] {P Q : Matrix I I ℝ} {v : Vec I} {c d : ℝ} {k m : ℕ}

namespace Partition
open Observe
variable {M T : W → Matrix I I ℝ} {z : W → W} {η : ℝ}

variable {l : ℕ} {G : Type} [NormedAddCommGroup G]

lemma sum_error (μ : Weights W) (f : Fin l → W → G)
    (h : ∀ j, μ.mean (fun i => ‖f j i‖^2) ≤ d) :
    μ.mean (fun i => ‖∑ j, f j i‖^2) ≤ (l:ℝ)^2 * d := by
  have hu (i : W) : ‖∑ j, f j i‖^2 ≤ (l:ℝ) * ∑ j, ‖f j i‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin l => (1:ℝ)) (fun j => ‖f j i‖)
  apply (μ.mean_mono hu).trans
  rw [Weights.mean_scale,Labels.mean_fin,pow_two,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (sum_le_sum (s := univ) (fun j _ => h j)).trans_eq (by simp)

lemma triple (a b c : G) :
    ‖a+b+c‖^2 ≤ 3*(‖a‖^2+‖b‖^2+‖c‖^2) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
    (add_le_add_left (norm_add_le _ _) _)) 2).trans
  nlinarith only [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖b‖-‖c‖),sq_nonneg (‖a‖-‖c‖)]


end Partition

end Quad
end Subthree.Frob
