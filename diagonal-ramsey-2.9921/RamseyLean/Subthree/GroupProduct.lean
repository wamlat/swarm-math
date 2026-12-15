import Subthree.GroupStageProduct

/-! Factorization for all orders of selections of mutually unlinked positions with arbitrary local tests on their matched neighbourhoods. -/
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

theorem local_product (hu : R.Binary) (hv : S.Binary) (h : S.μ = R.μ)
    (hn : Tendsto n U atTop) (hm : Monotone p) (hy : AEMeasurable Y (pairLaw R.μ))
    (hr : ∀ j, TestReady R S (B j) p)
    (hb : Observed R.μ Y (paired (R.matchKernel S)) b)
    (ha : Observed R.μ Y (R.localSelections S B) a)
    (hf : ∀ r, Observed R.μ Y (R.stageSelections S r B) (F r))
    (hd : ∀ j, Observed R.μ Y (R.localCount S (B j)) (D j))
    (ht : ∀ r j, Observed R.μ Y (R.stageCount S r (B j)) (H r j)) :
    ∀ᵐ z ∂typesLaw R.μ p, Integrable a (kernel R.μ p Y z) ∧
      (∀ j, Integrable (D j) (kernel R.μ p Y z)) ∧
      (∫ ω, a ω ∂kernel R.μ p Y z) = ∏ j, ∫ ω, D j ω ∂kernel R.μ p Y z := by
  have he (r) := stage_product h hn hm hy hr r (hf r) (ht r)
  have hl (j) := local_mean_limit hu hv h hn p hy (hd j) (F := fun r => H r j)
    (fun r => ht r j) hb
  have hi (j) := (hd j).integrable (local_square hu hv h (B j)) p hy
  filter_upwards [ha.integrable (local_selection_square hu hv h B) p hy,ae_all_iff.mpr hi,
    ae_all_iff.mpr he,ae_all_iff.mpr hl,selection_mean_limit hu hv h hn p hy ha hf hb]
    with z hz hD hF hL hA
  refine ⟨hz,hD,?_⟩
  exact tendsto_nhds_unique (hA.congr' (Eventually.of_forall hF))
    (tendsto_finsetProd (f := fun j r => ∫ ω, H r j ω ∂kernel R.μ p Y z)
      (a := fun j => ∫ ω, D j ω ∂kernel R.μ p Y z) univ fun j _ => hL j)

end Subthree.Frob.Lists
