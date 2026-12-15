import Subthree.BalancedInputs

/-! Uniform finite estimate for trimmed forms of order at least five. -/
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

namespace Trim
open Retain
open Localize.Fork (same_size same_op identity_op)
open Quad (kron flatten kron_op)

open Slots
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty I]
  {S T B C₀ D E : Finset A} {z y : Vec (A → I)}
  {d q t ε δ : ℝ}

open Coupling Observe
variable {p : A} {U₀ D₀ : Finset (Rest p)} {F : ℕ → ℝ} {X : A → W → Vec I}
  {L₀ τ H₀ : ℝ}

theorem high_estimate (p : A) (ha : 5 ≤ Fintype.card A)
    (a c C : ℝ) (F : ℕ → ℝ) (hb : 0 < b) (hd : 0 < δ) :
    ∃ τ N₀ : ℝ, 0 < τ ∧ 0 < N₀ ∧ ∀ n : ℝ, N₀ ≤ n →
      ∀ {W I : Type} [Fintype W] [Fintype I] [Nonempty I]
        {μ : Weights W} {X : A → W → Vec I} {z : Vec (A → I)},
      Rows μ X p n a c C F → Form z n b τ → |⟪z,averageWord μ X⟫| ≤ δ*n := by
  obtain ⟨D,hu,hv⟩ := two_colors p ha
  obtain ⟨τ,N₀,ht,hN,h⟩ := colored_estimate D (card_pos.mp (by omega)) (card_pos.mp (by omega))
    a c C F hb hd
  refine ⟨τ,N₀,ht,hN,?_⟩
  intro n hn W I _ _ _ μ X z hx hz
  exact h n hn hx (hz.colored hu hv)

end Trim

end Residual

end Subthree.Frob
