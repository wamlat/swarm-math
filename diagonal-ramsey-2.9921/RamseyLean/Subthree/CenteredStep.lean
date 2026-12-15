import Subthree.InterpolationTarget

/-! Decompose an extension by one row into the previous list, a single-row term and a centered interaction. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

open Ent Observe
variable {x y : W → Vec I} {f : W → ℝ} {n m : ℕ}

variable {σ : Weights (Fin n → W)} {R₀ : Matrix (Fin n → W) (Fin n → W) ℝ}
  {C : ℝ}

def Centered (μ : Weights W) (y : W → Vec I) := meanVec μ y = 0

lemma Centered.pair (h : Centered μ y) (v : Vec I) :
    μ.mean (fun i => ⟪v,y i⟫) = 0 := by
  rw [← mean_test,show meanVec μ y = 0 from h,inner_zero_right]

lemma Centered.reverse (h : Centered μ y) (v : Vec I) :
    μ.mean (fun i => ⟪y i,v⟫) = 0 := by
  simp_rw [fun i => real_inner_comm v (y i)]
  exact h.pair v

lemma centered_iff : Centered μ y ↔ ∀ v, μ.mean (fun i => ⟪v,y i⟫) = 0 := by
  refine ⟨Centered.pair,fun he => ?_⟩
  apply Residual.Localize.vec_ext
  intro v
  rw [inner_zero_right,mean_test,he]

structure Step (μ : Weights W) (f : (Fin n → W) → Vec I) (g : W → Vec I)
    (z : (Fin (n+1) → W) → Vec I) (h : (Fin n → W) → W → Vec I) : Prop where
  add : ∀ u i, z (Observe.cons i u) = f u+g i+h u i
  single : Centered μ g
  left : ∀ i, Centered (draws n μ) (fun u => h u i)
  right : ∀ u, Centered μ (h u)


end Coupling

end Subthree.Frob
