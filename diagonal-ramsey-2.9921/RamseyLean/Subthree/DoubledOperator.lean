import Subthree.ThreeInputForm

/-! Orient the joining edge so each copy has a nonempty input and output. This controls all nontrivial cuts. -/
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

lemma Triple.doubled_size (h : Triple Z n b τ) (hb : 0 ≤ b) : ‖doubled Z‖ ≤ b^2*n := by
  rw [Trim.doubled_size,sq,mul_assoc]
  exact (Op.transpose h.whole hb Z).trans (mul_le_mul_of_nonneg_left h.size hb)

lemma orient (he : P.disjSum Q = R₀) (hs : R₀.Nonempty) (ht : R₀ᶜ.Nonempty) :
    (Pᶜ.Nonempty ∧ Q.Nonempty) ∨ (P.Nonempty ∧ Qᶜ.Nonempty) := by
  rw [← card_pos,← he,card_disjSum] at hs
  rw [← card_pos,← joint_compl he,card_disjSum] at ht
  rw [← card_pos,← card_pos,← card_pos,← card_pos]
  rw [Finset.card_compl,Finset.card_compl] at ht ⊢
  omega

lemma Triple.bond_op (h : Triple Z n b τ) (hb : 0 ≤ b)
    (he : P.disjSum Q = R₀) (hs : R₀.Nonempty) (ht : R₀ᶜ.Nonempty) :
    Op (bond (triad Z P) (triad Z Q)) (b^2) := by
  intro _ _ M
  rcases orient he hs ht with ⟨hp,hq⟩|⟨hp,hq⟩
  · exact Trim.bond_op (F := triad Z P) (G := triad Z Q) (triad_op (h.slice_op _ hp)) (h.slice_op _ hq) hb M
  exact bond_op_rev (F := triad Z P) (G := triad Z Q) (h.slice_op _ hp) (triad_op (h.slice_op _ hq)) hb M

lemma Triple.doubled_op (h : Triple Z n b τ) (hb : 0 ≤ b)
    (hs : R₀.Nonempty) (ht : R₀ᶜ.Nonempty) :
    Op (cut R₀ (doubled Z)) (b^2) := by
  have he := R₀.toLeft_disjSum_toRight
  intro _ _ M
  exact same_op _ _ (doubled_cut Z he) (h.bond_op hb he hs ht) M

end Trim

end Residual

end Subthree.Frob
