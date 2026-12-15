import Subthree.RunMatchRectangle

/-! A local test weighted by a given signed variable inherits the lower bound from every finite stage. -/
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
  {P : ∀ i, L i → Finset (L i) → Prop} {X : ∀ i, Pair W i → ℝ}
variable [∀ i, Nonempty (W i)] {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [Nonempty Ω] {Y : Point (Pair W) → Ω} {a c : Ω → ℝ}

theorem local_nonneg (hu : R.Binary) (hv : S.Binary) (h : S.μ = R.μ)
    (hn : Tendsto n U atTop) (hp : Monotone p) (hy : AEMeasurable Y (pairLaw R.μ))
    (ha : Observed R.μ Y (R.localCount S P) a) (hc : Observed R.μ Y X c)
    (hs : Square (draws R.μ) (fun i w => paired (R.matchKernel S) i w * X i w))
    (ht : ∀ r, Square (draws R.μ) (fun i w => R.stageCount S r P i w * X i w))
    (hr : ∀ r (E F : Event W), ∃ z : ℝ, 0 ≤ z ∧ Tendsto (fun i =>
      (draws R.μ i).mean (masked (box E F) (fun i w => R.stageCount S r P i w * X i w) i))
        U (𝓝 z)) :
    ∀ᵐ u ∂typesLaw R.μ p, 0 ≤ ∫ ω, a ω * c ω ∂Loeb.kernel R.μ p Y u := by
  let Q := fun _ : Unit => P
  let Y' := R.augment S Q Y
  have hm := augment_meas h hy Q
  have hb : Observed R.μ Y' (paired (R.matchKernel S)) (fun ω => ω.2.1) :=
    ⟨measurable_snd.fst,(count_square R S h).converges⟩
  have hd := ha.lift Y' measurable_fst (fun _ => rfl)
  have hx := hc.lift Y' measurable_fst (fun _ => rfl)
  have hz := hd.weighted_limit (fun r => augmented_stage h Y Q r ()) hb hx hs p hm
    (fun r => stage_range hu hv r P) (by
      filter_upwards [stages_exact hu hv h hn] with _ hi
      exact hi.mono fun _ hj => hj.mono fun _ hk => hk P)
  have he := kernel_project (Y := Y) p hm measurable_fst (fun _ => rfl)
  have hf := ae_all_iff.mpr fun r => rect_nonneg hp hm
    ((augmented_stage h Y Q r ()).mul_score hx).meas
    ((augmented_stage h Y Q r ()).mul_score hx).conv (ht r) (hr r)
  filter_upwards [hz,he,hf] with u h1 h2 h3
  rw [h2,integral_map (f := fun ω => a ω * c ω) measurable_fst.aemeasurable
     (ha.meas.mul hc.meas).aestronglyMeasurable]
  exact ge_of_tendsto h1 (Eventually.of_forall h3)

end Subthree.Frob.Lists
