import Subthree.ListStageDomination

/-! Extend the original observation by one dominating count and every stage count at the selected prefix. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Tensor Tensor.Rooted
open scoped RealInnerProductSpace Matrix.Norms.Frobenius
variable {μ : ∀ i, Weights (W i)} {S : Lists W L n} {K J : Type}
open Cells MeasureTheory Loeb
variable [∀ i, DecidableEq (L i)] {p : ℕ → Level W}
  {I : ℕ → Type} [∀ i, Fintype (I i)]
  {X Z : Side R.μ I J}
  {P : K → ∀ i, L i → Finset (L i) → Prop}
variable [∀ i, Nonempty (W i)] {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [Nonempty Ω] {Y : Point (Pair W) → Ω} {H : J → Ω → ℝ}
  {T : ℕ → K → Ω → ℝ} {D : K → Ω → ℕ} {b : Ω → ℝ}
variable [Countable K] [Countable J]

abbrev Augmented (Ω K : Type) := Ω × ℝ × (ℕ → K → ℝ)

def augment (R S : Lists W L n) (P : K → ∀ i, L i → Finset (L i) → Prop)
    (Y : Point (Pair W) → Ω) (x : Point (Pair W)) : Augmented Ω K :=
  (Y x,Loeb.value (paired (R.matchKernel S)) x,
    fun r k => Loeb.value (R.stageCount S r (P k)) x)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem augment_meas (h : S.μ = R.μ) (hy : AEMeasurable Y (pairLaw R.μ))
    (P : K → ∀ i, L i → Finset (L i) → Prop) :
    AEMeasurable (R.augment S P Y) (pairLaw R.μ) :=
  hy.prodMk ((count_square R S h).converges.meas.aemeasurable.prodMk
    (AEMeasurable.of_eval fun r => AEMeasurable.of_eval fun k =>
      (stage_count_square R S h r (P k)).converges.meas.aemeasurable))

omit [StandardBorelSpace Ω] [Nonempty Ω] [Countable K] in
lemma augmented_stage (h : S.μ = R.μ) (Y : Point (Pair W) → Ω)
    (P : K → ∀ i, L i → Finset (L i) → Prop) (r : ℕ) (k : K) :
    Observed R.μ (R.augment S P Y) (R.stageCount S r (P k)) (fun ω => ω.2.2 r k) :=
  ⟨(measurable_pi_apply k).comp ((measurable_pi_apply r).comp measurable_snd.snd),
    (stage_count_square R S h r (P k)).converges⟩

end Subthree.Frob.Lists
