import Subthree.CenteredStep

/-! An additive test sees no contribution from an interaction centered in each variable. -/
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

variable {u : (Fin n → W) → Vec I} {v : (Fin (n+1) → W) → Vec I}
  {h : (Fin n → W) → W → Vec I} {g : W → Vec I}

namespace Step
variable (hs : Step μ u g v h)
include hs

lemma centered (hu : Centered (draws n μ) u) : Centered (draws (n+1) μ) v := by
  rw [centered_iff]
  intro z
  rw [draws_cons_mean]
  simp only [hs.add,inner_add_right,Weights.mean_add,Weights.mean_const,hs.single.pair,
    fun t => (hs.right t).pair z,add_zero,hu.pair]

lemma mixed (a : (Fin n → W) → Vec I) (b : W → Vec I) :
    (draws n μ).mean (fun t => μ.mean fun i => ⟪a t+b i,h t i⟫) = 0 := by
  simp only [inner_add_left,Weights.mean_add,fun t => (hs.right t).pair (a t),zero_add]
  rw [Weights.mean_comm]
  simp only [fun i => (hs.left i).pair (b i),Weights.mean_const]

lemma energy_next :
    energy (draws (n+1) μ) v = energy (draws n μ) u + energy μ g +
      (draws n μ).mean (fun t => energy μ (h t)) := by
  unfold energy
  rw [draws_cons_mean]
  simp only [hs.add,norm_add_sq_real,Weights.mean_add,Weights.mean_scale,
    Weights.mean_const,hs.single.pair,hs.mixed,add_zero,mul_zero]


end Step

end Coupling

end Subthree.Frob
