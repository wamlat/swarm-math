import Subthree.RunBatchPlain

/-! The countable convergence requirements for the graph-to-law transfer, before subsequence extraction. -/
noncomputable section
namespace Subthree
open Real Filter Finset Ultra Ramsey
open scoped Topology

namespace Approximation
variable {g : ℕ → Frame} {m : Ramsey.Mode} {M D a b z : ℝ} {i n : ℕ}

open MeasureTheory
open scoped ENNReal
variable {X Ω Y : Type} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Y]
  {C : Codes X} {H : Codes Y} {ρ : Measure X} {P : X → Measure Ω}
  {χ : Ω → Bool} {t : Trial Ω Y} {κ : X → Measure (Ω × Y)}
  {L : Filter ℕ} {φ : ℕ → ℕ}

def Moments (g : ℕ → Frame) (C : Codes X) (H : Codes Y)
    (ρ : Measure X) (χ : Ω → Bool) (t : Trial Ω Y) (κ : X → Measure (Ω × Y)) (L : Filter ℕ) :=
  ∀ (n : ℕ) (A : Set X), A ∈ C.sets → ∀ B ∈ H.sets, ∃ a b : ℝ,
    ENNReal.ofReal a = (∫⁻ u in A, t.seen χ κ n B u ∂ρ) ∧
    ENNReal.ofReal b = (∫⁻ u in A, (κ u) (Prod.snd ⁻¹' B) ∂ρ) ∧
    Along g t.mode (n + 1) t.price a b
      (∫ u in A, t.correction (n + 1) *
        (∫ p in Prod.snd ⁻¹' B, t.reduced p ∂κ u) ∂ρ) L

theorem Moments.keep (h : Moments g C H ρ χ t κ U) :
    Ultra.Retain (Moments g C H ρ χ t κ) := by
  let : Countable C.sets := C.count
  let : Countable H.sets := H.count
  have hw (n : ℕ) (A : C.sets) (B : H.sets) := h n A.val A.property B.val B.property
  choose a b ha hb hL using hw
  apply (Ultra.Retain.all fun n => Ultra.Retain.all fun A =>
    Ultra.Retain.all fun B => (hL n A B).keep).mono
  intro L h' n A hA B hB
  exact ⟨_,_,ha n ⟨A,hA⟩ ⟨B,hB⟩,hb n ⟨A,hA⟩ ⟨B,hB⟩,h' n ⟨A,hA⟩ ⟨B,hB⟩⟩

theorem Moments.core (h : Moments g C H ρ χ t κ (Filter.map φ atTop))
    (hf : ∀ᵐ u ∂ρ, IsFiniteMeasure (κ u))
    (hm : ∀ n B, B ∈ H.sets → Measurable (t.seen χ κ n B))
    (hp : ∀ᵐ u ∂ρ, IsProbabilityMeasure (P u)) :
    CoreLink (g ∘ φ) C H ρ P χ t κ := by
  refine ⟨hf,hm,hp,?_⟩
  intro n A hA B hB
  obtain ⟨_,_,ha,hb,hl⟩ := h n A hA B hB
  exact ⟨_,_,ha,hb,hl.approx⟩


end Approximation

end Subthree
