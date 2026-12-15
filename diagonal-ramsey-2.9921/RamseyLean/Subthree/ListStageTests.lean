import Subthree.ListStageSides

/-! A countable array of row tests prepares all joint cumulants for a prefix. -/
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

abbrev StageWords (K J : Type) := ℕ × Loeb.Word (K ⊕ J)

def stageTests (h : S.μ = R.μ) (P : K → ∀ i, L i → Finset (L i) → Prop)
    (X Z : Side R.μ I J) (w : StageWords K J) : TestArray R.μ :=
  Loeb.plan (joinSide (stageLeft R S P w.1) X)
    (joinSide (stageRight R S h K w.1) Z) w.2

def JointReady (h : S.μ = R.μ) (P : K → ∀ i, L i → Finset (L i) → Prop)
    (X Z : Side R.μ I J) (p : ℕ → Level W) := ∀ w, (stageTests h P X Z w).ready p

theorem stage_thin [Countable J] [Countable K] (h : S.μ = R.μ) (hp : Monotone p)
    (ht : JointReady h P X Z p) (hx : Reads X Z Y H)
    (hg : ∀ j, Growth R.μ (Tensor.component X.X j) 1)
    (hc : ∀ r k, Observed R.μ Y (R.stageCount S r (P k)) (T r k)) :
    ∀ᵐ u ∂typesLaw R.μ p, ∀ r, Bias.Thin (Loeb.kernel R.μ p Y u) (Sum.elim (T r) H) Bias.kind := by
  apply ae_all_iff.mpr
  intro r
  have hh : Reads (stageLeft R S P r) (stageRight R S h K r) Y (T r) := by
    refine ⟨hx.1,fun k => ?_⟩
    rw [stage_single]
    exact ⟨(hc r k).meas,(hc r k).conv⟩
  exact Prepared.thin (C := stageLeft R S P r) (D := stageRight R S h K r)
    (X := X) (Z := Z) hp (fun w => ht (r,w)) hh hx (stage_growth R S P r) hg

end Subthree.Frob.Lists
