import Subthree.TestEnergy

/-! The trace norm estimates bound the squared displacement divided by the squared graph power. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

open Ent.Normal
variable {τ ε : ℝ} {v : V → Vec I} {H : W → V → ℝ}

variable {γ q K₁ : ℝ}
variable {δ B M : ℝ}

variable {D}
namespace Estimates
variable (h : D.Estimates n t δ F ν v B)
include h

def displacementCost (τ B : ℝ) :=
  3*((2*τ^4)^2+(2*τ^2)^2+(τ^2)^2)*B^2

lemma square_bound (τ : ℝ) :
    μ.mean (fun i => ν.mean fun j => D.displacement n τ F i (v j)^2) ≤
      displacementCost τ B * n^2 := by
  have hh : B ≤ (B*n)^2 := (le_mul_of_one_le_right h.bpos.le h.power).trans
    (le_self_pow₀ (one_le_mul_of_one_le_of_one_le h.unit h.power) (by decide))
  apply (D.displacement_square n τ F ν v).trans
  have hs := mul_le_mul_of_nonneg_left (trace_square h.secondTrace) (sq_nonneg (2*τ^4))
  have he := mul_le_mul_of_nonneg_left (trace_square h.energyTrace) (sq_nonneg (2*τ^2))
  have hp := mul_le_mul_of_nonneg_left (h.square.trans hh) (sq_nonneg (τ^2))
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hs he) hp)
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq
  unfold displacementCost
  ring

lemma weighted (hg : D.Tails n τ F ν v H γ C) (he : 0 ≤ ε) (hb : 4*ε ≤ γ)
    (hm : 0 < M) (hl : 1+(C+exp 1)+displacementCost τ B ≤ M)
    (hu : M*((2*τ^4+τ^2)*B*t⁻¹ + 2*τ^2*B*δ) ≤ 1) :
    μ.mean (fun i => ν.mean fun j => D.test n τ ε F v H ν i j *
      D.displacement n τ F i (v j)) ≤ 2*n := by
  apply bounded_weighted_displacement h.npos (fun _ _ => sq_nonneg _) hm
    (D.test_fourth hg he hb) (h.square_bound τ) hl
  apply (mul_le_mul_of_nonneg_left (h.displacement_mean τ) hm.le).trans
  rw [← mul_assoc]
  exact mul_le_of_le_one_left h.npos.le hu


end Estimates

end Band

end Residual

end Subthree.Frob
