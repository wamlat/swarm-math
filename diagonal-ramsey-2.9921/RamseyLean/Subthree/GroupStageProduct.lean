import Subthree.GroupLocalMean

/-! At every fixed stage the conditional product identity applies to the decoded tests with their extra original-position exclusions. -/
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
variable [∀ i, DecidableEq (W i)] {D : Fin d → Ω → ℝ} {H : ℕ → Fin d → Ω → ℝ}

def TestReady (R S : Lists W L n) (P : ∀ i, L i → Finset (L i) → Prop)
    (p : ℕ → Level W) :=
  ∀ r, Ready (R.localList S r P) (R.rightStage S r) p

theorem prepare_test (R S : Lists W L n) (h : S.μ = R.μ) (hn : Tendsto n U atTop)
    (P : ∀ i, L i → Finset (L i) → Prop) :
    ∃ q : ℕ × ℕ → Level W, ∀ p : ℕ → Level W, (∀ a, ∀ᶠ n in atTop, q a ≤ p n) →
      TestReady R S P p := by
  choose q hq using fun r => prepare (R.localList S r P) (R.rightStage S r) hn h
  exact ⟨fun b => q b.1 b.2,fun p hp r => hq r p (fun m => hp (r,m))⟩

theorem stage_product (h : S.μ = R.μ) (hn : Tendsto n U atTop)
    (hm : Monotone p) (hy : AEMeasurable Y (pairLaw R.μ))
    (hr : ∀ j, TestReady R S (B j) p) (r : ℕ)
    (ha : Observed R.μ Y (R.stageSelections S r B) a)
    (ht : ∀ j, Observed R.μ Y (R.stageCount S r (B j)) (D j)) :
    ∀ᵐ z ∂typesLaw R.μ p, (∫ ω, a ω ∂kernel R.μ p Y z) =
      ∏ j, ∫ ω, D j ω ∂kernel R.μ p Y z := by
  have he := (stage_relation R S h hn r).factor
    (A := fun j => R.stageClass S r (B j)) (f := a) (Y := Y) (M := D)
    hn h hm hy (fun j => hr j r) (fun j => (ht j).meas) (fun j => (ht j).conv) ha.meas ha.conv
  exact he.mono fun _ hi => hi.2.2

end Subthree.Frob.Lists
