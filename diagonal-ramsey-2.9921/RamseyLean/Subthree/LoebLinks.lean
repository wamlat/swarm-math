import Subthree.LoebPairs

/-! Read pair labels from one shared sample with exact coherence for all refinements. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}

def observe (P : Level W) (x : Point (Pair W)) : P.Label × P.Label :=
  label (links P).tag x

lemma observe_spec (P : Level W) (x : Point (Pair W)) :
    ∀ᶠ i in U, (P.tag i (x.val i).1,P.tag i (x.val i).2) = observe P x :=
  label_spec (links P).tag x

lemma observe_follows {P Q : Level W} {t : Q.Label → P.Label}
    (h : ∀ i w, t (Q.tag i w) = P.tag i w) (x : Point (Pair W)) :
    Prod.map t t (observe Q x) = observe P x := by
  obtain ⟨i,hq,hp⟩ := ((observe_spec Q x).and (observe_spec P x)).exists
  rw [← hq,← hp]
  simp [h]

variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] (μ : ∀ i, Weights (W i))

abbrev pairLaw := law (draws μ)

lemma observe_integral (P : Level W) (g : P.Label → P.Label → ℝ) :
    (∫ x, g (observe P x).1 (observe P x).2 ∂pairLaw μ) = (P.law μ).avg g := by
  refine (label_integral (draws μ) (links P) (fun w => g w.1 w.2)).trans ?_
  change (∑ w : P.Label × P.Label, prob (draws μ) ((links P).event w) * g w.1 w.2) = _
  simp only [Fintype.sum_prod_type,links_event,box_prob,Weights.avg,Level.law]

end Subthree.Frob.Loeb
