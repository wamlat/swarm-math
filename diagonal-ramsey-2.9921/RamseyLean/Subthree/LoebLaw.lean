import Subthree.LoebMass

/-! A single probability measure realizing all internal graph events. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]
  (μ : ∀ i, Weights (W i))

lemma mass_empty : mass μ ∅ = 0 := by
  have ht := prob_lim μ (fun _ => ∅)
  have hh (i) : mark (fun _ => ∅ : Event W) i = fun _ => 0 := by funext w; simp [mark]
  simp only [hh,Weights.mean_const] at ht
  rw [← lift_empty,mass_lift,tendsto_nhds_unique ht tendsto_const_nhds,ENNReal.ofReal_zero]

lemma mass_all : mass μ Set.univ = 1 := by
  have ht := prob_lim μ (fun _ => Set.univ)
  have hh (i) : mark (fun _ => Set.univ : Event W) i = fun _ => 1 := by funext w; simp [mark]
  simp only [hh,Weights.mean_const] at ht
  rw [← lift_all,mass_lift,tendsto_nhds_unique ht tendsto_const_nhds,ENNReal.ofReal_one]

def content : AddContent ℝ≥0∞ (ringOf W) :=
  IsSetRing.addContent_of_union (mass μ) (isRing W) (mass_empty μ) (by
    rintro _ _ ⟨E,rfl⟩ ⟨F,rfl⟩ hd
    rw [← lift_union,mass_lift,mass_lift,mass_lift,pair_add μ hd,
      ENNReal.ofReal_add (prob_nn μ E) (prob_nn μ F)])

def law : Measure (Point W) :=
  (content μ).measure (isRing W).isSetSemiring le_rfl (countable_bound _)

lemma law_eq {S : Set (Point W)} (hs : S ∈ ringOf W) : law μ S = mass μ S :=
  (content μ).measure_eq (isRing W).isSetSemiring rfl (countable_bound _) hs

instance probability : IsProbabilityMeasure (law μ) :=
  ⟨(law_eq μ ⟨_,lift_all⟩).trans (mass_all μ)⟩

lemma law_lift (E : Event W) : law μ (lift E) = ENNReal.ofReal (prob μ E) :=
  (law_eq μ (internal E)).trans (mass_lift μ E)

end Subthree.Frob.Loeb
