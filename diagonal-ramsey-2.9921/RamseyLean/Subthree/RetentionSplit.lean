import Subthree.RunClippedTests

/-! A finite row partition with its actual masses and conditional laws. Labels of zero mass are included. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}

structure Split (μ : Weights W) (A : Type) [Fintype A] where
  tag : W → A
  law : Weights A
  part : A → Weights W
  total : ∀ f : A → W → ℝ, μ.mean (fun w => f (tag w) w) = law.mean (fun a => (part a).mean (f a))

lemma split_mean (μ : Weights W) (tag : W → A) (part : A → Weights W)
    (h : ∀ a, Ent.DensityLaw μ (part a) (fun w => Sampling.hit (tag w = a)))
    (f : A → W → ℝ) :
    μ.mean (fun w => f (tag w) w) = ∑ a, μ.mean (fun w => Sampling.hit (tag w = a)) *
      (part a).mean (f a) := by
  classical
  simp only [← fun a => (h a).test (f a),Flat.sum_mean]
  apply congrArg μ.mean
  funext w
  rw [sum_eq_single (tag w)]
  · rw [Sampling.hit_one rfl,one_mul]
  · intro a _ ha
    rw [Sampling.hit_zero (Ne.symm ha),zero_mul]
  simp

def splitOf (μ : Weights W) (tag : W → A) (part : A → Weights W)
    (h : ∀ a, Ent.DensityLaw μ (part a) (fun w => Sampling.hit (tag w = a))) :
    Split μ A where
  tag := tag
  part := part
  law := {
    mass := fun a => μ.mean (fun w => Sampling.hit (tag w = a))
    nonneg := fun _ => μ.mean_nonneg fun _ => (Sampling.hit_mem _).1
    total := by
      have he := split_mean μ tag part h (fun _ _ => 1)
      simpa only [Weights.mean_const,mul_one] using he.symm }
  total := split_mean μ tag part h

end Subthree.Frob.Residual.Retain
