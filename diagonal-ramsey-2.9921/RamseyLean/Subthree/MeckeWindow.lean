import Subthree.MeckeLaw

/-! Restricting to a measurable window commutes with insertion since the distinguished tuple stays fixed. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {G : Ω → Ξ}

def Paths.drawOn (D : Paths Ω) (r : ℕ) (S : Set Space) (k : ℕ) (P : Measure Ω) :=
  Measure.pi (fun _ : Fin k => (D.intensity P).restrict (visible r ∩ S))

lemma Paths.Law.drawOn_finite (hp : D.Law P) (r k : ℕ) (S : Set Space) :
    IsFiniteMeasure (D.drawOn r S k P) := by
  have := hp.restrict_finite r S
  unfold drawOn
  infer_instance

lemma Paths.Law.drawOn_eq (hp : D.Law P) (r k : ℕ) (hs : MeasurableSet S) :
    (D.draw r k P).restrict (every k S) = D.drawOn r S k P := by
  rw [draw,← hp.joint_marginal,Measure.restrict_map measurable_snd (every_meas k hs),
    ← D.joint_restrict r k hs,hp.marginal r k hs]
  rfl

theorem Paths.Law.mecke_on [IsFiniteMeasure P] (hp : D.Law P) (hg : Measurable G)
    (hi : D.Independent P G) (r k : ℕ) (hs : MeasurableSet S) :
    (D.joint r S k P).map (D.original G) =
      (P.prod (D.drawOn r S k P)).map (D.inserted G) := by
  have := hp.draw_finite r k
  have hm := (every_meas k hs).preimage (View.tuple_meas (Ξ := Ξ))
  have he := congrArg (fun m : Measure (View Ξ k) => m.restrict (View.tuple ⁻¹' every k S))
    (hp.mecke hg hi r k)
  rw [Measure.restrict_map (D.original_meas hg) hm,
    Measure.restrict_map (D.inserted_meas hg) hm] at he
  have hprod := Measure.prod_restrict (μ := P) (ν := D.draw r k P) Set.univ (every k S)
  rw [Measure.restrict_univ,hp.drawOn_eq r k hs] at hprod
  rw [D.joint_restrict r k hs,hprod]
  have hx : Set.univ ×ˢ every k S =
      ((Prod.snd : Ω × (Fin k → Space) → _) ⁻¹' every k S) :=
    Set.ext fun _ => and_iff_right (Set.mem_univ _)
  rw [hx]
  exact he

end Subthree.Frob.Prefix
