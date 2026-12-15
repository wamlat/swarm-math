import Subthree.MixedStep

/-! The centered interaction is orthogonal to every additive test on the list. -/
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

lemma signal_next (hu : Centered (draws n μ) u) (x : W → Vec I) :
    signal μ x v = signal μ x u + rowSignal μ x g := by
  have he : (draws n μ).mean (fun t => μ.mean fun i => ⟪x i,u t⟫) = 0 := by
    rw [Weights.mean_comm]
    simp only [hu.pair,Weights.mean_const]
  unfold signal rowSignal
  rw [draws_cons_mean]
  have hc (i : W) (t : Fin n → W) :
      sumVec x (Observe.cons i t) = sumVec x t+x i := (sumVec_cons x i t).trans (add_comm _ _)
  simp only [hc,hs.add,inner_add_right,Weights.mean_add]
  rw [hs.mixed,add_zero]
  simp only [inner_add_left,Weights.mean_add,Weights.mean_const,hs.single.pair,
    he,add_zero,zero_add]

end Step

end Coupling

end Subthree.Frob
