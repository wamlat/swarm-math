import Subthree.ListStageSample

/-! The actual local counts inherit cumulant suppression on the original sample, simultaneously for all finite words. -/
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

theorem local_thin (hu : R.Binary) (hv : S.Binary) (h : S.μ = R.μ)
    (hn : Tendsto n U atTop) (hp : Monotone p)
    (ht : JointReady h P X Z p) (hx : Reads X Z Y H)
    (hg : ∀ j, Growth R.μ (Tensor.component X.X j) 1)
    (hm : ∀ k, Measurable (D k))
    (hd : ∀ k, Observed R.μ Y (R.localCount S (P k)) (fun ω => (D k ω:ℝ))) :
    ∀ᵐ u ∂typesLaw R.μ p,
      Bias.Thin (Loeb.kernel R.μ p Y u) (Bias.together D H) Bias.kind := by
  let Y' := R.augment S P Y
  have hy := augment_meas h hx.1 P
  have hb : Observed R.μ Y' (paired (R.matchKernel S)) (fun ω => ω.2.1) :=
    ⟨measurable_snd.fst,(count_square R S h).converges⟩
  let T := fun r k (ω : Augmented Ω K) => ω.2.2 r k
  have ha := stage_dominated (D := fun k => D k ∘ Prod.fst) (T := T)
    hu hv h hn p hy hb (augmented_stage h Y P)
    (fun k => (hd k).lift Y' measurable_fst (fun _ => rfl))
  have hs := stage_thin (T := T) h hp ht (hx.extend hy measurable_fst (fun _ => rfl))
    hg (augmented_stage h Y P)
  have he := kernel_project (Y := Y) p hy measurable_fst (fun _ => rfl)
  filter_upwards [ha,hs,he] with u h1 h2 h3
  rw [h3]
  exact Bias.count_limit measurable_fst hm (fun j => (hx.2 j).1) h1 h2

end Subthree.Frob.Lists
