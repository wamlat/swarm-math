import Subthree.ListGramSide

/-! All marked test counts at one fixed stage share the same finite vector space. -/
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

abbrev PatternLabels (L : ℕ → Type) (r i : ℕ) := L i × Patterns r

def stageLeft (R S : Lists W L n) (P : K → ∀ i, L i → Finset (L i) → Prop) (r : ℕ) :
    Side R.μ (PatternLabels L r) K :=
  gramSide (fun k => R.localList S r (P k)) (fun _ => rfl)

def stageRight (R S : Lists W L n) (h : S.μ = R.μ) (K : Type) (r : ℕ) :
    Side R.μ (PatternLabels L r) K :=
  gramSide (fun _ => R.rightStage S r) (fun _ => h)

lemma stage_single (R S : Lists W L n) (h : S.μ = R.μ)
    (P : K → ∀ i, L i → Finset (L i) → Prop) (r : ℕ) (k : K) :
    single (stageLeft R S P r) (stageRight R S h K r) k = R.stageCount S r (P k) :=
  gram_single (fun k => R.localList S r (P k)) (fun _ => R.rightStage S r)
    (fun _ => rfl) (fun _ => h) k

lemma stage_growth (R S : Lists W L n) (P : K → ∀ i, L i → Finset (L i) → Prop)
    (r : ℕ) (k : K) :
    Growth R.μ (Tensor.component (stageLeft R S P r).X k) 2 :=
  gram_growth (fun k => R.localList S r (P k)) (fun _ => rfl) k

end Subthree.Frob.Lists
