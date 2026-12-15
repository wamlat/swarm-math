import Subthree.PathMoments

/-! An integrable test of the outcome and its ordered tuples gives an integrable sum on the original law. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {f g : Space → ℝ}
variable {F G : Ω × (Fin k → Space) → ℝ}

def Paths.stat (D : Paths Ω) (r : ℕ) (S : Set Space) (F : Ω × (Fin k → Space) → ℝ) (ω : Ω) :=
  ∑ a ∈ choices (D.members r S ω) k, F (ω,D.atRow ω ∘ a)

lemma Paths.stat_meas (D : Paths Ω) (r : ℕ) (hs : MeasurableSet S) (hf : Measurable F) :
    Measurable (D.stat r S F) := by
  apply measurable_by_cases (D.members_event r hs)
    (f := fun t ω => ∑ a ∈ choices t k, F (ω,D.atRow ω ∘ a))
  intro t
  exact Finset.measurable_sum _ fun a _ => hf.comp (measurable_id.prodMk (D.positions_meas a))

lemma Paths.stat_integral_pos (D : Paths Ω) (r : ℕ) (hs : MeasurableSet S) (P : Measure Ω)
    (hf : Measurable F) (hn : ∀ z, 0 ≤ F z) (hi : Integrable F (D.joint r S k P)) :
    Integrable (D.stat r S F) P ∧
      ∫ ω, D.stat r S F ω ∂P = ∫ z, F z ∂D.joint r S k P := by
  have he : ∫⁻ z, ENNReal.ofReal (F z) ∂D.joint r S k P =
      ∫⁻ ω, ENNReal.ofReal (D.stat r S F ω) ∂P := by
    rw [D.joint_integral r hs P hf.ennreal_ofReal]
    exact lintegral_congr fun _ => (ENNReal.ofReal_sum_of_nonneg fun _ _ => hn _).symm
  have hp (ω) : 0 ≤ D.stat r S F ω := sum_nonneg fun _ _ => hn _
  have ht : Integrable (D.stat r S F) P :=
    ⟨(D.stat_meas r hs hf).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hp)).mpr
        (he.symm.trans_lt hi.lintegral_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn),
    ← ofReal_integral_eq_lintegral_ofReal ht (Eventually.of_forall hp)] at he
  exact ⟨ht,(ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hp) (integral_nonneg hn)).mp he.symm⟩

end Subthree.Frob.Prefix
