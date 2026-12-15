import Subthree.TriadSlices

/-! Any slot of an order-four form may serve as the joining index of two copies. -/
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

def restIndex (p : A) : ↥(({p} : Finset A)ᶜ) ≃ Rest p :=
  Equiv.subtypeEquivRight fun i => by simp

lemma Form.whole_op (hz : Form z n b τ) (p : A) (hc : 1 < Fintype.card A) :
    Op (face p z) b := by
  have he : ({p} : Finset A)ᶜ.Nonempty := by
    rw [← card_pos,Finset.card_compl,card_singleton]
    omega
  intro _ _ M
  refine op_of_cut (singletonRead p I) ((restIndex p).arrowCongr (Equiv.refl I))
    ?_ (hz.op {p} (singleton_nonempty _) he) M
  exact fun t => face_at p z t

structure Triple (Z : Matrix I (A → I) ℝ) (n b τ : ℝ) : Prop where
  count : Fintype.card A = 3
  size : ‖Z‖ ≤ b*n
  whole : Op Z b
  slice_op : ∀ P : Finset A, P.Nonempty → Op (slice Z P) b
  gram : ∀ P : Finset A, 2 ≤ P.card → Pᶜ.Nonempty → ‖(slice Z P)ᵀ * slice Z P‖ ≤ τ*n

lemma Form.triple (hz : Form z n b τ) (p : A) (hc : Fintype.card A = 4) (hb : 0 ≤ b) :
    Triple (face p z) n b τ := by
  refine ⟨by have := rest_count p; omega,?_,hz.whole_op p (by omega),?_,?_⟩
  · rw [face,flat_norm]
    exact hz.size
  · intro P hp _ _ M
    exact face_op hb (hz.op (promoted P) hp.map ⟨p,mem_compl.mpr (output_out P)⟩) M
  intro P hp hq
  rw [face_gram]
  apply hz.gram
  · rwa [promoted_card]
  rw [promoted_rest]
  have := card_pos.mpr hq
  omega

end Trim

end Residual

end Subthree.Frob
