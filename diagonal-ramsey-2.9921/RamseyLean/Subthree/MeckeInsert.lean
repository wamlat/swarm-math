import Subthree.MeckeMasses

/-! Reading the augmented configuration adds the multiplicity of every selected prefix. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {G : Ω → Ξ}

lemma scatter_order (s : ℕ) (y : Fin k → Space) (b : Mark s) :
    ((scatter y).map (cut s)) {b} = (orderVector (heads s y) b:ℝ≥0∞) := by
  rw [Measure.map_apply (cut_meas s) (measurableSet_singleton _),scatter,Measure.finsetSum_apply,
    order_card,Fintype.card_subtype,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  simp only [Measure.dirac_apply,Set.indicator,Set.mem_preimage,Set.mem_singleton_iff,Pi.one_apply,
    heads]
  by_cases hj : cut s (y j) = b <;> simp [hj]

lemma Paths.cloud_singleton (D : Paths Ω) (s : ℕ) (ω : Ω) (b : Mark s) :
    ((D.cloud s ω).map (cut s)) {b} = (D.array s ω b:ℝ≥0∞) := by
  rw [Measure.map_apply (cut_meas s) (measurableSet_singleton _)]
  change D.cloud s ω (cylinder b) = _
  rw [D.cloud_apply s ω (cylinder_meas _)]
  exact D.cylinder_sum b ω

omit [MeasurableSpace Ξ] in
lemma Paths.inserted_read (D : Paths Ω) (G : Ω → Ξ) (s : ℕ) (z : Ω × (Fin k → Space))
    (hz : z.2 ∈ every k (visible s)) :
    View.read s (D.inserted G z) =
      (G z.1,masses (D.array s z.1 + orderVector (heads s z.2)),heads s z.2) := by
  simp only [View.read,inserted,scatter_full hz (visible_meas s),Measure.map_add _ _ (cut_meas s)]
  congr 2
  apply masses_of_singletons
  intro b
  rw [Measure.add_apply,cloud_singleton,scatter_order,Pi.add_apply,Nat.cast_add]

end Subthree.Frob.Prefix
