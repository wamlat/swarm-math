import Subthree.WordMixedFactor

/-! Given the two row types, the mixed admissible count has the product of the prescribed class means as its conditional expectation. -/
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

theorem Relation.mixed_conditional (hg : Relation R S G) (hn : Tendsto n U atTop)
    (hp : ∀ j, (R.onlyClass (A j)).Suitable (T j)) (hq : ∀ j, S.Suitable (V j))
    (h : S.μ = R.μ) (hm : Monotone p) (hy : AEMeasurable Y (Loeb.pairLaw R.μ))
    (hb : ∀ j, Measurable (J j)) (hf : ∀ j, Loeb.Converges (Loeb.draws R.μ)
      (paired ((R.onlyClass (A j)).forecastKernel S (T j) (V j)))
      (fun x => J j (Loeb.project p x))) (hmf : Measurable f)
    (hj : Loeb.Converges (Loeb.draws R.μ) (paired (R.classWords S G A))
      (fun x => f (Y x))) :
    ∀ᵐ z ∂Loeb.typesLaw R.μ p, Integrable f (Loeb.kernel R.μ p Y z) ∧
      (∫ ω, f ω ∂Loeb.kernel R.μ p Y z) = ∏ j, J j z := by
  have hs := class_square R S h G A
  have he := hg.mixed_rectangle hn hp hq h hf
  apply Loeb.conditional_match hm hy hmf (hj.integrable hs.first.choose_spec)
    (Finset.measurable_prod univ fun j _ => hb j) (he (fun _ => ∅) (fun _ => ∅)).1
  intro E B
  exact tendsto_nhds_unique (hj.on_event hs (Loeb.box E B)) (he E B).2

end Subthree.Frob.Lists
