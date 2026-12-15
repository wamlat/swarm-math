import Subthree.ColoredForms

/-! Uniform pairing estimate with two colors. The tolerance and lower size threshold are independent of both the weights and the dimension. -/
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

theorem colored_estimate (D : Finset (Rest p)) (hi : D.Nonempty) (hj : Dᶜ.Nonempty)
    (a c C : ℝ) (F : ℕ → ℝ) (hb : 0 < b) (hd : 0 < δ) :
    ∃ τ N₀ : ℝ, 0 < τ ∧ 0 < N₀ ∧ ∀ n : ℝ, N₀ ≤ n →
      ∀ {W I : Type} [Fintype W] [Fintype I] [Nonempty I]
        {μ : Weights W} {X : A → W → Vec I} {z : Vec (A → I)},
      Rows μ X p n a c C F → Colored z D n b τ → |⟪z,averageWord μ X⟫| ≤ δ*n := by
  obtain ⟨i,hi⟩ := hi
  obtain ⟨j,hj⟩ := hj
  have hp : 0 < max a b := hb.trans_le (le_max_right _ _)
  obtain ⟨L,hl,he⟩ := Slots.interpolate hd C c hp.le F hi (mem_compl.mp hj)
  have hL : 0 < L := by linarith
  refine ⟨max a b/L/costScale p F,2*L,div_pos (div_pos hp hL) (costScale_pos _ _),
    by positivity,?_⟩
  intro n hn W I _ _ _ μ X z hx hz
  have hN : 0 ≤ n := (by positivity : 0 ≤ 2*L).trans hn
  rw [face_signal p]
  exact (he n hn hx.source (hz.inputs hx hN hb.le) (hz.mono hx rfl)).le

end Trim

end Residual

end Subthree.Frob
