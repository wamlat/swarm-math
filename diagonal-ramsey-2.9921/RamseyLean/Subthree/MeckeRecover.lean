import Subthree.MeckeCenter

/-! The same measurable score recovers the original residual under selection and the shifted residual under insertion. -/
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
variable [IsProbabilityMeasure P] {Y : Ω → ℝ} {φ : ℕ → ℕ}

omit [MeasurableSpace Ξ] [IsProbabilityMeasure P] in
lemma Recovery.original (h : Recovery D P Y f φ) (G : Ω → Ξ) (r k : ℕ)
    (hs : MeasurableSet S) :
    ∀ᵐ z ∂D.joint r S k P, View.recover (D.intensity P) φ f (D.original G z) = Y z.1 := by
  filter_upwards [(D.joint_fst P r k hs).ae h.2] with z hz
  simp only [View.recover,finalValue,View.center,D.original_total]
  exact hz.limsup_eq

omit [MeasurableSpace Ξ] [IsProbabilityMeasure P] in
theorem Recovery.inserted (h : Recovery D P Y f φ) (hp : D.Law P) (G : Ω → Ξ)
    (r k : ℕ) (hs : MeasurableSet S) :
    ∀ᵐ z ∂P.prod (D.drawOn r S k P),
      View.recover (D.intensity P) φ f (D.inserted G z) = Y z.1 + ∑ j, f (z.2 j) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.2,
    Measure.quasiMeasurePreserving_snd.ae (hp.drawOn_mem r k hs)] with z hz hv
  apply Tendsto.limsup_eq
  apply Tendsto.congr' _ (hz.add (tendsto_const_nhds (x := ∑ j, f (z.2 j))))
  filter_upwards [h.1.tendsto_atTop.eventually (eventually_ge_atTop r)] with n hn
  simp only [View.center,Paths.center,D.inserted_total]
  have he (j : Fin k) : (visible (φ n)).indicator f (z.2 j) = f (z.2 j) :=
    Set.indicator_of_mem (visible_mono hn (Set.mem_univ_pi.mp hv j).1) _
  simp_rw [he]
  ring

end Subthree.Frob.Prefix
