import Subthree.PairedColors

/-! The doubled form satisfies the colored interpolation hypotheses. Only the special family of cuts enters the Gram estimate. -/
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

lemma Triple.colored (h : Triple Z n b τ) (hb : 0 ≤ b)
    {j k : Rest p} (hne : k ≠ j) :
    Colored (doubled Z) (tint j) n (b^2) (b^2*τ) := by
  refine ⟨h.doubled_size hb,fun _ hs ht => h.doubled_op hb hs ht,?_⟩
  intro S hs hm
  obtain ⟨hl,hr⟩ := tint_met hne hm
  have hu : (promoted S).toLeftᶜ.Nonempty := by
    exact ⟨p,mem_compl.mpr fun he => output_out S (mem_toLeft.mp he)⟩
  have hv : 2 ≤ (promoted S)ᶜ.card := by
    rw [promoted_rest,Finset.card_compl]
    have := cut_lt hs
    rw [card_univ] at this
    omega
  exact h.doubled_gram hb (promoted S).toLeft_disjSum_toRight hl hu hr hv

lemma distinct_inputs (p : A) (ha : Fintype.card A = 3) :
    ∃ j k : Rest p, k ≠ j := by
  have := rest_count p
  obtain ⟨k,_,j,_,hne⟩ := one_lt_card.mp
    (show 1 < (univ : Finset (Rest p)).card by rw [card_univ]; omega)
  exact ⟨j,k,hne⟩

end Trim

end Residual

end Subthree.Frob
