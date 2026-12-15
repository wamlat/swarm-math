import Subthree.WordReady

/-! A conditional identity for every realization of the class counts and the admissible tuple count, with no predictions in the conclusion. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells MeasureTheory
variable {S : Lists W L n} {G : ∀ i, L i → L i → Prop}
  {μ : ∀ i, Weights (W i)} {F : Loeb.Point (Loeb.Pair W) → ℝ}
variable [∀ i, Nonempty (W i)] [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (L i)]
  {P Q : Partition W n}
open ProbabilityTheory Tensor.Rooted
variable {p : ℕ → Level W}
  {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {Y : Loeb.Point (Loeb.Pair W) → Ω} {f : Ω → ℝ} {g : Loeb.Types p → ℝ}
variable {A : Fin d → ∀ i, Set (L i)} {T V : Fin d → Partition W n}
  {J : Fin d → Loeb.Types p → ℝ}

theorem Relation.factor (hg : Relation R S G) (hn : Tendsto n U atTop)
    (h : S.μ = R.μ) (hm : Monotone p) (hy : AEMeasurable Y (Loeb.pairLaw R.μ))
    (hr : ∀ j, Ready (R.onlyClass (A j)) S p)
    {M : Fin d → Ω → ℝ} (hM : ∀ j, Measurable (M j))
    (ht : ∀ j, Loeb.Converges (Loeb.draws R.μ) (paired ((R.onlyClass (A j)).matchKernel S))
      (fun x => M j (Y x))) (hf : Measurable f)
    (hj : Loeb.Converges (Loeb.draws R.μ) (paired (R.classWords S G A))
      (fun x => f (Y x))) :
    ∀ᵐ z ∂Loeb.typesLaw R.μ p, Integrable f (Loeb.kernel R.μ p Y z) ∧
      (∀ j, Integrable (M j) (Loeb.kernel R.μ p Y z)) ∧
      (∫ ω, f ω ∂Loeb.kernel R.μ p Y z) =
        ∏ j, ∫ ω, M j ω ∂Loeb.kernel R.μ p Y z := by
  unfold Ready at hr
  choose T V J hp hq hb he using hr
  have ha (j) : ∀ᵐ z ∂Loeb.typesLaw R.μ p, Integrable (M j) (Loeb.kernel R.μ p Y z) ∧
      (∫ ω, M j ω ∂Loeb.kernel R.μ p Y z) = J j z :=
    forecast_mean (R := R.onlyClass (A j)) (S := S) (Y := Y) (f := M j) hn (hp j) (hq j) h hm hy (hb j) (he j) (hM j) (ht j)
  filter_upwards [hg.mixed_conditional (A := A) (J := J) (Y := Y) (f := f) hn hp hq h hm hy hb he hf hj,
    ae_all_iff.mpr ha] with z hz ha
  exact ⟨hz.1,fun j => (ha j).1,hz.2.trans (prod_congr rfl fun j _ => (ha j).2.symm)⟩

end Subthree.Frob.Lists
