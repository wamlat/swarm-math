import Subthree.DoubledOperator

/-! When a cut splits a triple the larger piece permits a small fourth norm. The paired estimate works whichever side this is. -/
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

lemma Triple.back_gram (h : Triple Z n b τ) (hp : P.Nonempty) (hr : 2 ≤ Pᶜ.card) :
    ‖(leg (reverseLeg (triad Z P)))ᵀ * leg (reverseLeg (triad Z P))‖ ≤ τ*n := by
  rw [same_fourth _ _ (triad_reverse Z P)]
  exact h.gram _ hr (by rwa [compl_compl])

lemma Triple.paired_gram (h : Triple Z n b τ) (hb : 0 ≤ b)
    (hp : P.Nonempty) (hr : Pᶜ.Nonempty) :
    ‖(paired (triad Z P))ᵀ * paired (triad Z P)‖ ≤ b^2*(τ*n) := by
  by_cases hc : 2 ≤ P.card
  · exact paired_small (triad_base P h.whole) (triad_op (h.slice_op _ hr))
      (h.gram P hc hr) hb
  have hv : 2 ≤ Pᶜ.card := by rw [Finset.card_compl,h.count]; omega
  exact paired_small_rev (F := triad Z P) (triad_base P h.whole) (h.slice_op _ hp) (h.back_gram hp hv) hb

lemma Triple.split_gram (h : Triple Z n b τ) (hb : 0 ≤ b) (he : P.disjSum Q = R₀)
    (hp : P.Nonempty) (hr : Pᶜ.Nonempty) (hq : Q.Nonempty) (hs : Qᶜ.Nonempty) :
    fourth R₀ (doubled Z) ≤ (b^2*τ)*n := by
  rw [fourth,same_fourth _ _ (doubled_cut Z he),mul_assoc]
  exact bond_small (h.paired_gram hb hp hr) (h.paired_gram hb hq hs)

end Trim

end Residual

end Subthree.Frob
