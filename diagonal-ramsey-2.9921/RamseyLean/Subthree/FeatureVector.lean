import Subthree.FeatureBilinear

/-! Pack the edge test, its entropy and the two column factors into one vector. Mean stability replaces the constant coordinate. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Features
open _root_.Matrix Rates
variable {I J K W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype W] [Fintype V]
  {μ σ ρ τ : Weights W} {ν γ : Weights V}
  {n : ℕ} {B C D : ℝ} {z : W → Vec I} {x : W → Vec J} {y : W → Vec K}

open Residual.Pivot Ent.Normal
variable {π₀ : Weights W} {γ₀ : Bool → Weights V}
  {P : W → W → ℝ} {H : Bool → W → V → ℝ}
  {Q : W → V → ℝ} {ξ a b : ℝ}

abbrev Space (W V : Type) := (W ⊕ W) ⊕ (V ⊕ V)

def edge (P : W → W → ℝ) (v i : W) := P i v
def edgeLog (P : W → W → ℝ) (v i : W) := Ent.xlog (P i v)

def view (ν : Weights V) (Q : W → V → ℝ) (v : W) := scalar ν (Q v)

def observe (π₀ : Weights W) (γ₀ : Bool → Weights V)
    (P : W → W → ℝ) (H : Bool → W → V → ℝ) (v : W) : Vec (Space W V) :=
  pairVec (pairVec (view π₀ (edge P) v) (view π₀ (edgeLog P) v))
    (pairVec (view (γ₀ true) (H true) v) (view (γ₀ false) (H false) v))

lemma edge_block : Block (observe π₀ γ₀ P H) (view π₀ (edge P)) :=
  read ⟨fun i => Sum.inl (Sum.inl i),fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩
    (fun _ _ => rfl)

lemma log_block : Block (observe π₀ γ₀ P H) (view π₀ (edgeLog P)) :=
  read ⟨fun i => Sum.inl (Sum.inr i),fun _ _ h => Sum.inr.inj (Sum.inl.inj h)⟩
    (fun _ _ => rfl)

lemma col_block (j : Bool) : Block (observe π₀ γ₀ P H) (view (γ₀ j) (H j)) := by
  cases j
  · exact read ⟨fun i => Sum.inr (Sum.inr i),fun _ _ h => Sum.inr.inj (Sum.inr.inj h)⟩
      (fun _ _ => rfl)
  exact read ⟨fun i => Sum.inr (Sum.inl i),fun _ _ h => Sum.inl.inj (Sum.inr.inj h)⟩
    (fun _ _ => rfl)


end Features

end Subthree
