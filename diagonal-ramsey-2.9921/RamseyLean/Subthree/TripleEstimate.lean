import Subthree.DoubledEnergy

/-! A uniform bound for the average squared length of a trimmed three-input evaluation. -/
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

open Localize.Fork (jointKeys joint_whole joint_compl joinInput empty_unique noKeys)
variable {Z : Matrix I (A → I) ℝ} {P Q : Finset A} {R₀ : Finset (A ⊕ A)}
  {Y : A → W → Vec I}

theorem triple_estimate (p : A) (ha : Fintype.card A = 3)
    (a c C : ℝ) (F : ℕ → ℝ) (hb : 0 < b) (hd : 0 < δ) :
    ∃ τ N₀ : ℝ, 0 < τ ∧ 0 < N₀ ∧ ∀ n : ℝ, N₀ ≤ n →
      ∀ {W I : Type} [Fintype W] [Fintype I] [Nonempty I]
        {μ : Weights W} {X : A → W → Vec I} {Z : Matrix I (A → I) ℝ},
      Rows μ X p n a c C F → Triple Z n b τ → energy μ (evaluate Z X) ≤ δ*n := by
  obtain ⟨j,k,hne⟩ := distinct_inputs p ha
  have hi : (tint j).Nonempty := ⟨leftLeaf j,by simp [tint]⟩
  have hj : (tint j)ᶜ.Nonempty := ⟨leftLeaf k,mem_compl.mpr (tint_out hne).1⟩
  have hb' := pow_pos hb 2
  obtain ⟨τ,N₀,ht,hN,h⟩ := colored_estimate (tint j) hi hj a c C F hb' hd
  refine ⟨τ / b^2,N₀,div_pos ht hb',hN,?_⟩
  intro n hn W I _ _ _ μ X Z hx hz
  have hf := hz.colored hb.le hne
  rw [mul_div_cancel₀ _ hb'.ne'] at hf
  rw [← doubled_energy]
  exact (le_abs_self _).trans (h n hn hx.double hf)

end Trim

end Residual

end Subthree.Frob
