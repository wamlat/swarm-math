import Subthree.InterpolateForms

/-! With at least four inputs, put at least two in each class. Every required split has at least two labels on both sides. -/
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

lemma rest_count (p : A) : 1 + Fintype.card (Rest p) = Fintype.card A := by
  simpa only [Fintype.card_sum,Fintype.card_unit] using Fintype.card_congr (singleIndex p)

lemma two_colors (p : A) (ha : 5 ≤ Fintype.card A) :
    ∃ D : Finset (Rest p), 2 ≤ D.card ∧ 2 ≤ Dᶜ.card := by
  have ht := rest_count p
  obtain ⟨D,_,hd⟩ := exists_subset_card_eq (s := (univ : Finset (Rest p)))
    (n := 2) (by rw [card_univ]; omega)
  exact ⟨D,hd.ge,by rw [Finset.card_compl]; omega⟩

lemma both_internal (hd : 2 ≤ D₀.card) (he : 2 ≤ D₀ᶜ.card)
    (hs : U₀ ∈ cuts univ) (hm : U₀ᶜ ⊆ D₀ ∨ U₀ᶜ ⊆ D₀ᶜ) :
    2 ≤ (promoted U₀).card ∧ 2 ≤ (promoted U₀)ᶜ.card := by
  rw [promoted_card,promoted_rest]
  have ht := cut_lt hs
  rw [card_univ] at ht
  rw [Finset.card_compl] at he ⊢
  rcases hm with h|h
  · have hh := card_le_card h
    rw [Finset.card_compl] at hh
    omega
  have hh := card_le_card h
  rw [Finset.card_compl,Finset.card_compl] at hh
  omega

lemma Form.colored (h : Form z n b τ) (hd : 2 ≤ D₀.card) (he : 2 ≤ D₀ᶜ.card) :
    Colored z D₀ n b τ := by
  refine ⟨h.size,h.op,?_⟩
  intro S hs hm
  obtain ⟨hs₁,hs₂⟩ := both_internal hd he hs hm
  exact h.gram _ hs₁ hs₂

end Trim

end Residual

end Subthree.Frob
