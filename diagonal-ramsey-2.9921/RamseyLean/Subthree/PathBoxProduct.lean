import Subthree.PathMatchMean

/-! The uncoloured marginal agrees with the product of restricted intensities on each box, including zero mass cases. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {J : Type} [Fintype J]
open Labels
variable {a : Fin k → Mark s} {h : r ≤ s}

lemma Paths.Law.joint_box (hp : D.Law P) (h : r ≤ s) (a : Fin k → Mark s) :
    (D.joint r Set.univ k P).map Prod.snd (box a) =
      ∏ j, (D.intensity P).restrict (visible r) (cylinder (a j)) := by
  rw [D.joint_box]
  by_cases ha : ∀ j, inside h (a j)
  · obtain ⟨hi,he⟩ := hp.matching_mean ha
    rw [count_integral hi,he,ENNReal.ofReal_prod_of_nonneg (fun j _ =>
      integral_nonneg (fun _ => Nat.cast_nonneg _))]
    apply prod_congr rfl
    intro j _
    rw [D.restrict_cylinder P (ha j),count_integral ((hp.factorials s).first (a j))]
  have he := D.outside_count ha
  simp only [he,card_empty,Nat.cast_zero,lintegral_zero]
  obtain ⟨j,hj⟩ := not_forall.mp ha
  symm
  apply prod_eq_zero (mem_univ j)
  rw [Measure.restrict_apply (cylinder_meas _),outside_disjoint hj,measure_empty]

theorem Paths.Law.joint_marginal (hp : D.Law P) (r k : ℕ) :
    (D.joint r Set.univ k P).map Prod.snd =
      Measure.pi (fun _ : Fin k => (D.intensity P).restrict (visible r)) := by
  have : IsFiniteMeasure ((D.intensity P).restrict (visible r)) :=
    isFiniteMeasure_restrict.mpr (hp.finite r).ne
  symm
  apply box_ext r
  intro s h a
  rw [hp.joint_box h,box_eq,Measure.pi_pi]

end Subthree.Frob.Prefix
