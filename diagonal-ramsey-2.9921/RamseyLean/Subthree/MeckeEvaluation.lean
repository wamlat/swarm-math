import Subthree.MeckeCuts

/-! The generated sigma algebra reveals the local counting measure on every measurable set. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {G : Ω → Ξ}

lemma View.points_meas (r : ℕ) :
    Measurable (fun x : View Ξ k => x.points r) := by
  apply Measure.measurable_of_measurable_coe
  have hm : Measurable (fun x : View Ξ k => x.points r Set.univ) :=
    cut_eval (le_refl r) Set.univ
  apply MeasurableSpace.induction_on_inter
    (C := fun B _ => Measurable (fun x : View Ξ k => x.points r B))
    (cuts_generate r) (cuts_inter r)
  · simp only [measure_empty]
    exact measurable_const
  · rintro _ ⟨s,h,B,rfl⟩
    exact cut_eval h B
  · intro B hb h
    have he (x : View Ξ k) : x.points r Bᶜ = x.points r Set.univ - x.points r B := by
      have := x.finite r
      exact measure_compl hb (measure_ne_top _ _)
    simp_rw [he]
    exact hm.sub h
  intro f hd hf hh
  simp_rw [measure_iUnion hd hf]
  exact Measurable.tsum hh

def View.amount (r : ℕ) (S : Set Space) (x : View Ξ k) := x.points r S

lemma View.amount_meas (r : ℕ) (hs : MeasurableSet S) :
    Measurable (amount (Ξ := Ξ) (k := k) r S) :=
  (Measure.measurable_coe hs).comp (points_meas r)

end Subthree.Frob.Prefix
