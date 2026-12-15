import Subthree.PredictionApproximation

/-! Conditions guaranteed by countably many events in the hyperfilter can all be retained along a single ordinary subsequence. -/
noncomputable section
namespace Subthree.Ultra
open Real Filter Finset
open scoped Topology RealInnerProductSpace

def Retain (P : Filter ℕ → Prop) : Prop :=
  ∃ F : Filter ℕ, F.IsCountablyGenerated ∧ U ≤ F ∧ ∀ G ≤ F, P G

namespace Retain

variable {P Q : Filter ℕ → Prop}

theorem mono (h : Retain P) (hu : ∀ F, P F → Q F) : Retain Q := by
  obtain ⟨F,hF,hU,h⟩ := h
  exact ⟨F,hF,hU,fun G hg => hu _ (h G hg)⟩

theorem and (h : Retain P) (g : Retain Q) : Retain (fun F => P F ∧ Q F) := by
  obtain ⟨F,hF,hU,h⟩ := h
  obtain ⟨G,hG,hV,g⟩ := g
  exact ⟨F ⊓ G,inferInstance,le_inf hU hV,fun L hl =>
    ⟨h _ (hl.trans inf_le_left),g _ (hl.trans inf_le_right)⟩⟩

theorem all {B : Type} [Countable B] {S : B → Filter ℕ → Prop}
    (h : ∀ b, Retain (S b)) : Retain (fun F => ∀ b, S b F) := by
  choose F hc hu hp using h
  exact ⟨⨅ b, F b,inferInstance,le_iInf hu,fun G hg b => hp b G (hg.trans (iInf_le F b))⟩

theorem event {p : ℕ → Prop} (h : ∀ᶠ i in U, p i) : Retain (fun F => ∀ᶠ i in F, p i) :=
  ⟨Filter.principal {i | p i},inferInstance,le_principal_iff.mpr h,
    fun _ hg => le_principal_iff.mp hg⟩

theorem limit {B : Type} {L : Filter B} [L.IsCountablyGenerated] {u : ℕ → B}
    (h : Tendsto u U L) : Retain (fun F => Tendsto u F L) :=
  ⟨comap u L,inferInstance,tendsto_iff_comap.mp h,fun _ hg => tendsto_iff_comap.mpr hg⟩

theorem extract (h : Retain P) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ P (Filter.map φ atTop) := by
  obtain ⟨F,hF,hU,h⟩ := h
  have hn : (atTop ⊓ F).NeBot := neBot_of_le (le_inf Nat.hyperfilter_le_atTop hU)
  obtain ⟨u,hu⟩ := Filter.exists_seq_tendsto (atTop ⊓ F)
  obtain ⟨ht,hf⟩ := tendsto_inf.mp hu
  obtain ⟨v,hv,hm⟩ := strictMono_subseq_of_tendsto_atTop ht
  exact ⟨u ∘ v,hm,h _ (hf.comp hv.tendsto_atTop)⟩

end Retain

end Subthree.Ultra
