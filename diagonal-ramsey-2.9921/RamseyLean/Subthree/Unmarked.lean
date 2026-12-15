import Subthree.Outside

/-! Recover the unweighted factorial moments from the same attached
measures that gave the prices. Independence only concerns the outside
variables and each uncoloured tally in a finite window. -/
noncomputable section
namespace Subthree.Poisson
open Ramsey Real Filter MeasureTheory Compare Finset
open scoped ENNReal

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {μ : Measure Ω} {B : Window Ω M} {a : Model Ω M}

def Counts (μ : Measure Ω) (w : ∀ k : ℕ, Ω → List (Fin k → M)) (Λ : Measure M) :=
  ∀ k (H : (Fin k → M) → ℝ≥0∞), Measurable H →
    (∫⁻ x, Tally (w k) H x ∂μ) = ∫⁻ y, H y ∂Measure.pi (fun _ : Fin k => Λ)

def Window.count (B : Window Ω M) (k : ℕ) (H : (Fin k → M) → ℝ≥0∞) (w : Ω) :=
  (((B.points w).tuples k).map H).sum

def Free (B : Window Ω M) (μ : Measure Ω) (a : Model Ω M) :=
  ∀ k (H : (Fin k → M) → ℝ≥0∞), Measurable H →
    μ.map (fun w => (rest B a w,B.count k H w)) =
    (μ.map (rest B a)).prod (μ.map (B.count k H))

lemma Counts.integral {w : ∀ k : ℕ, Ω → List (Fin k → M)}
    (h : Counts μ w B.intensity)
    (en : ∀ k x, (w k x).Perm ((B.points x).tuples k))
    (k : ℕ) {f : M → ℝ} (hm : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (hi : Integrable f B.intensity) :
    (∫⁻ x, B.count k (productTest (fun _ => f)) x ∂μ) =
      ENNReal.ofReal ((∫ y, f y ∂B.intensity)^k) := by
  let H := productTest (fun _ : Fin k => f)
  have he (x : Ω) : B.count k H x = Tally (w k) H x := by
    rw [Tally.sum]
    exact ((en k x).map H).sum_eq.symm
  have mh : Measurable H := (Finset.measurable_prod
    (f := fun i (y : Fin k → M) => f (y i)) _ (fun i _ =>
       hm.comp (measurable_pi_apply i))).ennreal_ofReal
  let F (i : Fin k) := f
  let Λ := fun _ : Fin k => B.intensity
  have hg : Integrable (fun y : Fin k → M => ∏ i, f (y i)) (Measure.pi Λ) :=
    Integrable.fintype_prod (μ := Λ) (f := F) (fun _ => hi)
  have hp : 0 ≤ᵐ[Measure.pi Λ] (fun y : Fin k → M => ∏ i, f (y i)) :=
    Eventually.of_forall (fun y => prod_nonneg fun i _ => hn _)
  rw [lintegral_congr he, h k H mh]
  have hr := ofReal_integral_eq_lintegral_ofReal hg hp
  rw [show (∫ y : Fin k → M, ∏ i, f (y i) ∂Measure.pi Λ) =
      (∫ y, f y ∂B.intensity)^k by
      simpa only [F,Λ,prod_const,card_univ,Fintype.card_fin] using
        integral_fin_nat_prod_eq_prod (E := fun _ : Fin k => M) (μ := Λ) F] at hr
  exact hr.symm

lemma Free.background [IsProbabilityMeasure μ] (hf : Free B μ a)
    {w : ∀ k : ℕ, Ω → List (Fin k → M)} (h : Counts μ w B.intensity)
    (en : ∀ k x, (w k x).Perm ((B.points x).tuples k)) : Background B a μ := by
  intro F mF f hm hn hi k
  let H := productTest (fun _ : Fin k => f)
  have mh : Measurable H := (Finset.measurable_prod
    (f := fun i (y : Fin k → M) => f (y i)) _ (fun i _ =>
       hm.comp (measurable_pi_apply i))).ennreal_ofReal
  have mc : Measurable (B.count k H) := B.meas _ _ mh
  have mr := rest_meas B a
  have eq := lintegral_prod_mul (μ := μ.map (rest B a)) (ν := μ.map (B.count k H))
    mF.aemeasurable (measurable_id'.aemeasurable)
  rw [← hf k H mh,lintegral_map (f := fun z : (Plane × ℝ) × ℝ≥0∞ => F z.1 * z.2)
    ((mF.comp measurable_fst).mul measurable_snd)
    (mr.prodMk mc),lintegral_map mF mr,lintegral_map measurable_id' mc] at eq
  exact eq.trans (congrArg (_ * ·) (h.integral en k hm hn hi))

end Subthree.Poisson
