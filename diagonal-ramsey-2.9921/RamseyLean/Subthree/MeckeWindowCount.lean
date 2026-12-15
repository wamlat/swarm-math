import Subthree.MeckeTotals

/-! When the tuple lies in the selection window, insertion increments its size by the tuple length. -/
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

lemma Paths.cloud_card (D : Paths Ω) (r : ℕ) (S : Set Space) (ω : Ω) :
    D.cloud r ω S = ((D.members r S ω).card:ℝ≥0∞) := by
  rw [cloud,Measure.finsetSum_apply,members,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : D.track i ω ∈ S <;> simp [Measure.dirac_apply,Set.indicator,hi]

lemma scatter_mass (hr : y ∈ every k (visible r ∩ S)) :
    (scatter y).restrict (visible r) S = (k:ℝ≥0∞) := by
  have hv : y ∈ every k (visible r) :=
    Set.mem_univ_pi.mpr fun j => (Set.mem_univ_pi.mp hr j).1
  rw [scatter_full hv (visible_meas _),scatter,Measure.finsetSum_apply]
  have he (j : Fin k) : Measure.dirac (y j) S = 1 :=
    (Measure.dirac_apply _ _).trans (Set.indicator_of_mem (Set.mem_univ_pi.mp hr j).2 _)
  simp [he]

omit [MeasurableSpace Ξ] in
lemma Paths.original_amount (D : Paths Ω) (G : Ω → Ξ) (r : ℕ) (S : Set Space)
    (z : Ω × (Fin k → Space)) :
    View.amount r S (D.original G z) = ((D.members r S z.1).card:ℝ≥0∞) := D.cloud_card r S z.1

omit [MeasurableSpace Ξ] in
lemma Paths.inserted_amount (D : Paths Ω) (G : Ω → Ξ) (r : ℕ) (S : Set Space)
    (z : Ω × (Fin k → Space)) (hz : z.2 ∈ every k (visible r ∩ S)) :
    View.amount r S (D.inserted G z) = ((D.members r S z.1).card:ℝ≥0∞) + k := by
  simp only [View.amount,inserted,Measure.add_apply,D.cloud_card,scatter_mass hz]

end Subthree.Frob.Prefix
