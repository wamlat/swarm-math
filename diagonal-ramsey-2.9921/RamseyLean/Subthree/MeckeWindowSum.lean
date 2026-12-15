import Subthree.MeckeWindowCount

/-! Each jump in the selected window is added with its exact multiplicity. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {G : Ω → Ξ}
variable {f g : Space → ℝ} {y : Fin k → Space}

lemma Paths.total_indicator (D : Paths Ω) (r : ℕ) (S : Set Space)
    (f : Space → ℝ) (ω : Ω) :
    D.total r Set.univ (S.indicator f) ω = D.total r S f ω := by
  rw [total,members_all,total,members,sum_filter]
  rfl

omit [MeasurableSpace Ξ] in
lemma Paths.original_sum (D : Paths Ω) (G : Ω → Ξ) (r : ℕ) (S : Set Space)
    (f : Space → ℝ) (z : Ω × (Fin k → Space)) :
    View.total r (S.indicator f) (D.original G z) = (D.points r S z.1).total f := by
  rw [original_total,total_indicator,points_total]

omit [MeasurableSpace Ξ] in
lemma Paths.inserted_sum (D : Paths Ω) (G : Ω → Ξ) (r : ℕ) (S : Set Space)
    (f : Space → ℝ) (z : Ω × (Fin k → Space)) (hz : z.2 ∈ every k (visible r ∩ S)) :
    View.total r (S.indicator f) (D.inserted G z) =
      (D.points r S z.1).total f + ∑ j, f (z.2 j) := by
  rw [inserted_total,total_indicator,points_total]
  refine congrArg (_ + ·) (sum_congr rfl fun j _ => ?_)
  have he := Set.mem_univ_pi.mp hz j
  rw [Set.indicator_of_mem he.1,Set.indicator_of_mem he.2]

lemma Paths.Law.drawOn_mem (hp : D.Law P) (r k : ℕ) (hs : MeasurableSet S) :
    ∀ᵐ y ∂D.drawOn r S k P, y ∈ every k (visible r ∩ S) := by
  have := hp.restrict_finite r S
  simp only [every,Set.mem_univ_pi]
  exact ae_all_iff.mpr fun j => (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin k => (D.intensity P).restrict (visible r ∩ S)) j).ae
      (ae_restrict_mem ((visible_meas r).inter hs))

end Subthree.Frob.Prefix
