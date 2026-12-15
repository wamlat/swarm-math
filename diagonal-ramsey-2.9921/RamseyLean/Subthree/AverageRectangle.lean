import Subthree.AveragePowerLower

/-! Finite rectangles and the law obtained by conditioning on either set. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Averaging
variable {W V : Type} [Fintype W] [Fintype V]
  {μ ρ σ θ : Weights W} {ν : Weights V} {K : V → W → ℝ}
  {M L a b c d p ε D : ℝ} {n k : ℕ} {f g : W → ℝ}

open ES
variable [DecidableEq W] [DecidableEq V] {A : Finset V} {B : Finset W}

def rect (ν : Weights V) (μ : Weights W) (K : V → W → ℝ) (A : Finset V) (B : Finset W) :=
  ∑ i ∈ A, ∑ w ∈ B, (ν.mass i * μ.mass w) * K i w

def cutLaw (μ : Weights W) (B : Finset W) :=
  Classical.choose (Ent.densityLaw (f := fun w => if w ∈ B then 1 else 0) μ
    (fun _ => by split <;> norm_num))

lemma cut_law (μ : Weights W) (B : Finset W) :
    Ent.DensityLaw μ (cutLaw μ B) (fun w => if w ∈ B then 1 else 0) :=
  Classical.choose_spec (Ent.densityLaw μ (fun _ => by split <;> norm_num))

lemma cut_test (μ : Weights W) (B : Finset W) (f : W → ℝ) :
    ∑ w ∈ B, μ.mass w * f w = mass μ B * (cutLaw μ B).mean f := by
  rw [mass_mean,← (cut_law μ B).test]
  simp [Weights.mean,ite_mul,mul_ite]

lemma cut_point (μ : Weights W) (B : Finset W) (w : W) :
    (cutLaw μ B).mass w * mass μ B = μ.mass w * (if w ∈ B then 1 else 0) := by
  rw [mass_mean]
  exact ((cut_law μ B).masses w).symm

omit [DecidableEq W] in
lemma rect_columns (ν : Weights V) (μ : Weights W) (K : V → W → ℝ)
    (A : Finset V) (B : Finset W) :
    rect ν μ K A B = mass ν A * ∑ w ∈ B, μ.mass w * (cutLaw ν A).mean (fun i => K i w) := by
  rw [rect,sum_comm,mul_sum]
  apply sum_congr rfl
  intro w _
  rw [mul_left_comm,← cut_test,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end Averaging

end Subthree
