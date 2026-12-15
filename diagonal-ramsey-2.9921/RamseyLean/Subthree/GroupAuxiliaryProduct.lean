import Subthree.GroupAuxiliary

/-! Apply the conditional identity on the extended sample without requiring any auxiliary variables in the original one. -/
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

theorem extended_product (hu : R.Binary) (hv : S.Binary) (h : S.μ = R.μ)
    (hn : Tendsto n U atTop) (hm : Monotone p) (hy : AEMeasurable Y (pairLaw R.μ))
    (hr : ∀ j, TestReady R S (B j) p)
    (ha : Observed R.μ Y (R.localSelections S B) a)
    (hd : ∀ j, Observed R.μ Y (R.localCount S (B j)) (D j)) :
    let Z := R.withStages S B Y
    ∀ᵐ z ∂typesLaw R.μ p, (∫ ω, a ω.1 ∂kernel R.μ p Z z) =
      ∏ j, ∫ ω, D j ω.1 ∂kernel R.μ p Z z := by
  intro Z
  have hb : Observed R.μ Z (paired (R.matchKernel S)) (fun ω => ω.2.1) :=
    ⟨measurable_snd.fst,(count_square R S h).converges⟩
  have hf (r) : Observed R.μ Z (R.stageSelections S r B) (fun ω => ω.2.2.1 r) :=
    ⟨(measurable_pi_apply r).comp measurable_snd.snd.fst,(stage_selection_square R S h r B).converges⟩
  have ht (r j) : Observed R.μ Z (R.stageCount S r (B j)) (fun ω => ω.2.2.2 r j) :=
    ⟨(measurable_pi_apply j).comp ((measurable_pi_apply r).comp measurable_snd.snd.snd),
      (stage_count_square R S h r (B j)).converges⟩
  have he := local_product (D := fun j => D j ∘ Prod.fst)
    (H := fun r j (ω : Extended Ω d) => ω.2.2.2 r j)
    hu hv h hn hm (withStages_meas h hy B) hr hb (ha.lift Z measurable_fst (fun _ => rfl)) hf
    (fun j => (hd j).lift Z measurable_fst (fun _ => rfl)) ht
  exact he.mono fun _ hi => hi.2.2

end Subthree.Frob.Lists
