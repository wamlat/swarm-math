import Subthree.WordConditional

/-! Conditional factorial identity of Section 46 for every fixed order on a common row type space. -/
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

theorem Relation.conditional (hg : Relation R S G) (hn : Tendsto n U atTop)
    (hp : R.Suitable P) (hq : S.Suitable Q) (h : S.μ = R.μ)
    (hm : Monotone p) (hy : AEMeasurable Y (Loeb.pairLaw R.μ))
    (hb : Measurable g) (hf : Loeb.Converges (Loeb.draws R.μ) (paired (R.forecastKernel S P Q))
      (fun x => g (Loeb.project p x))) (hmf : Measurable f)
    (hj : Loeb.Converges (Loeb.draws R.μ) (paired (R.restricted S G d))
      (fun x => f (Y x))) :
    ∀ᵐ z ∂Loeb.typesLaw R.μ p, Integrable f (Loeb.kernel R.μ p Y z) ∧
      (∫ ω, f ω ∂Loeb.kernel R.μ p Y z) = g z ^ d := by
  have ht : Loeb.Converges (Loeb.draws R.μ)
      (fun i w => paired (R.forecastKernel S P Q) i w ^ d) (fun x => g (Loeb.project p x) ^ d) :=
    hf.mono fun _ hi => hi.pow d
  have hi := ht.integrable (count_powers (R.conditioned P) (S.conditioned Q) h d).first.choose_spec
  exact Loeb.conditional_match hm hy hmf
    (hj.integrable (restricted_square R S h G d).first.choose_spec) (hb.pow_const d) hi
    (hg.on_rectangle hn hp hq h hf hj)

end Subthree.Frob.Lists
