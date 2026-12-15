import Subthree.ListStageLimit

/-! Use the leader and mark tests to obtain cumulant suppression for the decoded multiplicities. -/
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

variable {z : ∀ i, L i ↪ ℕ} {tag : ∀ i, Finset (L i) → K}

theorem group_thin (hu : R.Binary) (hv : S.Binary) (h : S.μ = R.μ)
    (hn : Tendsto n U atTop) (hp : Monotone p)
    (ht : JointReady h (kind z tag) X Z p) (hx : Reads X Z Y H)
    (hg : ∀ j, Growth R.μ (Tensor.component X.X j) 1)
    (hd : ∀ k, Recorded R.μ Y (R.multiplicity S z tag k) (D k)) :
    ∀ᵐ u ∂typesLaw R.μ p,
      Bias.Thin (Loeb.kernel R.μ p Y u) (Bias.together D H) Bias.kind :=
  local_thin hu hv h hn hp ht hx hg (fun k => (hd k).meas) (fun k => (hd k).count)

end Subthree.Frob.Lists
