import Subthree.FourPairing

/-! Uniform estimate for all trimmed forms with one distinguished source and at least three other slots. -/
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

theorem form_estimate (p : A) (ha : 4 ≤ Fintype.card A)
    (a c C : ℝ) (F : ℕ → ℝ) (hb : 0 < b) (hd : 0 < δ) :
    ∃ τ N₀ : ℝ, 0 < τ ∧ 0 < N₀ ∧ ∀ n : ℝ, N₀ ≤ n →
      ∀ {W I : Type} [Fintype W] [Fintype I] [Nonempty I]
        {μ : Weights W} {X : A → W → Vec I} {z : Vec (A → I)},
      Rows μ X p n a c C F → Form z n b τ → |⟪z,averageWord μ X⟫| ≤ δ*n := by
  rcases ha.eq_or_lt with h|h
  · exact four_estimate p h.symm a c C F hb hd
  exact high_estimate p h a c C F hb hd

end Trim

end Residual

end Subthree.Frob
