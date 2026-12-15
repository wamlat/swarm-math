import Subthree.RemovalNegative

/-! It suffices to test the score against counts on the negative sets of the approximations, at each finite prefix. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
open Ramsey Compare
variable {M : Type} [MeasurableSpace M] {τ : Trial Ω M} {κ : Measure (Ω × M)}
  {Λ : Measure M} {a : Ramsey.Model Ω Space} {j : Bool} {t : ℝ}
variable {u : ℕ → Space → ℝ} {f : Space → ℝ}

theorem Paths.ae_of_visible {p : Space → Prop}
    (h : ∀ r, ∀ᵐ y ∂(D.intensity P).restrict (visible r), p y) :
    ∀ᵐ y ∂D.intensity P, p y := by
  have hh := (ae_restrict_iUnion_iff visible p).mpr h
  rw [visible_union,ae_restrict_iff' (measurableSet_singleton _).compl] at hh
  filter_upwards [hh,D.nonzero P] with y hy hn
  exact hy hn

theorem Paths.Law.sign [IsProbabilityMeasure P] (hp : D.Law P)
    (hi : D.Independent P (pair a)) (hb : ∀ j, Represents D P (a.residual j) (a.jump j))
    (hc : Centered P a j 0) (hu : ∀ m, Measurable (u m))
    (ht : ∀ᵐ y ∂D.intensity P, Tendsto (fun m => u m y) atTop (𝓝 (a.jump j y)))
    (hn : ∀ r m, 0 ≤ ∫ ω, D.number r (below (u m)) ω * a.totalScore j ω ∂P) :
    ∀ᵐ y ∂D.intensity P, 0 ≤ a.jump j y := by
  apply Paths.ae_of_visible
  intro r
  have : IsFiniteMeasure ((D.intensity P).restrict (visible r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hp.finite r⟩
  apply sign_of_below hu (ae_restrict_of_ae ht) (((hb j).lp.restrict _).integrable (by norm_num))
  intro m
  rw [Measure.restrict_restrict (below_meas (hu m)),Set.inter_comm,
    ← (hp.jump_mean hi hb hc r (below_meas (hu m))).2]
  exact hn r m

end Subthree.Frob.Prefix
