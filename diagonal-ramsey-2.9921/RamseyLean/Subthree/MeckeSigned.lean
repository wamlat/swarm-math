import Subthree.MeckeWindow

/-! Signed integrals against finite sums of atoms are measurable on the space of configurations. -/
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

def posSum (f : Space → ℝ) (m : Measure Space) :=
  ∫⁻ z, ENNReal.ofReal (f z) ∂m

def signedSum (f : Space → ℝ) (m : Measure Space) :=
  (posSum f m).toReal - (posSum (-f) m).toReal

lemma signed_meas (hf : Measurable f) : Measurable (signedSum f) :=
  (Measure.measurable_lintegral hf.ennreal_ofReal).ennreal_toReal.sub
    (Measure.measurable_lintegral (Measurable.neg hf).ennreal_ofReal).ennreal_toReal

lemma signed_add {m n : Measure Space}
    (hm : ∀ g, posSum g m ≠ ⊤) (hn : ∀ g, posSum g n ≠ ⊤) :
    signedSum f (m + n) = signedSum f m + signedSum f n := by
  have he (g : Space → ℝ) : posSum g (m + n) = posSum g m + posSum g n :=
    lintegral_add_measure _ _ _
  simp only [signedSum,he,ENNReal.toReal_add (hm _) (hn _)]
  ring

variable {I : Type} (t : Finset I) (x : I → Space)

lemma pos_atoms (f : Space → ℝ) :
    posSum f (∑ i ∈ t, Measure.dirac (x i)) = ∑ i ∈ t, ENNReal.ofReal (f (x i)) := by
  simp only [posSum,lintegral_finsetSum_measure,lintegral_dirac]

lemma pos_atoms_finite (f : Space → ℝ) :
    posSum f (∑ i ∈ t, Measure.dirac (x i)) ≠ ⊤ := by
  rw [pos_atoms]
  exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top

lemma signed_atoms (f : Space → ℝ) :
    signedSum f (∑ i ∈ t, Measure.dirac (x i)) = ∑ i ∈ t, f (x i) := by
  simp only [signedSum,pos_atoms,ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ← sum_sub_distrib,Pi.neg_apply,ENNReal.toReal_ofReal']
  apply sum_congr rfl
  intro i _
  rcases le_total 0 (f (x i)) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

end Subthree.Frob.Prefix
