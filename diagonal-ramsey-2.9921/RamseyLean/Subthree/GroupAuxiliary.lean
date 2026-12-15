import Subthree.GroupUnique

/-! All auxiliary counts for a fixed tuple of tests can be adjoined to any common observation. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells MeasureTheory
variable {S : Lists W L n}
variable [∀ i, DecidableEq (L i)]
  {P : ∀ i, L i → Finset (L i) → Prop} {r i : ℕ} {w : Loeb.Pair W i}
variable {B : Fin d → ∀ i, L i → Finset (L i) → Prop}
open Loeb Tensor.Rooted
variable [∀ i, Nonempty (W i)]
  {p : ℕ → Level W} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {Y : Loeb.Point (Loeb.Pair W) → Ω} {a b : Ω → ℝ} {F : ℕ → Ω → ℝ}

abbrev Extended (Ω : Type) (d : ℕ) := Ω × ℝ × (ℕ → ℝ) × (ℕ → Fin d → ℝ)

def withStages (R S : Lists W L n) (B : Fin d → ∀ i, L i → Finset (L i) → Prop)
    (Y : Point (Pair W) → Ω) (x : Point (Pair W)) : Extended Ω d :=
  (Y x,Loeb.value (paired (R.matchKernel S)) x,
    fun r => Loeb.value (R.stageSelections S r B) x,
    fun r j => Loeb.value (R.stageCount S r (B j)) x)

omit [∀ i, Nonempty (W i)] in
lemma stage_count_square (R S : Lists W L n) (h : S.μ = R.μ) (r : ℕ)
    (P : ∀ i, L i → Finset (L i) → Prop) :
    Square (draws R.μ) (R.stageCount S r P) :=
  count_square (R.localList S r P) (R.rightStage S r) h

omit [∀ i, Nonempty (W i)] in
lemma stage_selection_square (R S : Lists W L n) (h : S.μ = R.μ) (r : ℕ)
    (B : Fin d → ∀ i, L i → Finset (L i) → Prop) :
    Square (draws R.μ) (R.stageSelections S r B) :=
  class_square (R.leftStage S r) (R.rightStage S r) h
    (fun i => pullPairs (Patterns r) (R.distinctGroups S i)) (fun j => R.stageClass S r (B j))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem withStages_meas (h : S.μ = R.μ) (hy : AEMeasurable Y (pairLaw R.μ))
    (B : Fin d → ∀ i, L i → Finset (L i) → Prop) :
    AEMeasurable (R.withStages S B Y) (pairLaw R.μ) :=
  hy.prodMk ((count_square R S h).converges.meas.aemeasurable.prodMk
    ((AEMeasurable.of_eval fun r => (stage_selection_square R S h r B).converges.meas.aemeasurable).prodMk
      (AEMeasurable.of_eval fun r => AEMeasurable.of_eval fun j =>
        (stage_count_square R S h r (B j)).converges.meas.aemeasurable)))

end Subthree.Frob.Lists
