import Subthree.ProcessWitness

/-! Choose one list scale before the row law, coordinate dimensions and power are given. -/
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

variable {N B : ℝ} {u₀ : (Fin n → W) → Vec J} {y₀ : (Fin n → W) → Vec I}
  {T : Coeff (Fin n → W) J I} {P : Finset ℕ}

theorem uniform_interpolation {δ : ℝ} (hδ : 0 < δ) (B C c : ℝ) (m : ℕ) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧
      ∀ N : ℝ, 2*L₀ ≤ N → ∃ n : ℕ, n*L₀ ≤ N ∧ N ≤ 2*n*L₀ ∧ 1 ≤ (n:ℝ) ∧
        ∀ {W I : Type} [Fintype W] [Fintype I] {μ : Weights W} {x y : W → Vec I},
        Source μ x N c C → Construction μ N B L₀ n m y → |rowSignal μ x y| < δ*N := by
  obtain ⟨s,ht⟩ := target_exists hδ (max B (C*B)) C c m
  refine ⟨scale s m,ht.1.trans (scale_limits ht.1 m),fun N hn => ?_⟩
  have hs := choose_length ht.1 rfl hn
  refine ⟨_,hs.short,hs.long,hs.count,?_⟩
  intro W I _ _ μ x y hx hy
  exact (hy.witness hx hs).small hx hδ ht hs

end Coupling

end Subthree.Frob
