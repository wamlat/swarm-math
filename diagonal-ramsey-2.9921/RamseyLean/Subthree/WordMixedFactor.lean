import Subthree.WordMixedPrediction

/-! Factorization of the admissible sum on every internal rectangle in the row pair space. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells MeasureTheory
variable {S : Lists W L n} {G : ∀ i, L i → L i → Prop}
  {μ : ∀ i, Weights (W i)} {F : Loeb.Point (Loeb.Pair W) → ℝ}
variable [∀ i, Nonempty (W i)] [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (L i)]
  {P Q : Partition W n}
variable {A : Fin d → ∀ i, Set (L i)} {T V : Fin d → Partition W n}
  {J : Fin d → Loeb.Point (Loeb.Pair W) → ℝ}

theorem Relation.mixed_rectangle (hg : Relation R S G) (hn : Tendsto n U atTop)
    (hp : ∀ j, (R.onlyClass (A j)).Suitable (T j)) (hq : ∀ j, S.Suitable (V j))
    (h : S.μ = R.μ) (hf : ∀ j, Loeb.Converges (Loeb.draws R.μ)
      (paired ((R.onlyClass (A j)).forecastKernel S (T j) (V j))) (J j))
    (E B : Event W) :
    Integrable (fun x => ∏ j, J j x) (Loeb.pairLaw R.μ) ∧
    Tendsto (fun i => (Loeb.draws R.μ i).mean (Loeb.masked (Loeb.box E B)
      (paired (R.classWords S G A)) i)) U
      (𝓝 (∫ x in Loeb.lift (Loeb.box E B), ∏ j, J j x ∂Loeb.pairLaw R.μ)) := by
  obtain ⟨Z,ht,hz⟩ := observe_with R E T
  obtain ⟨Y,hv,hy⟩ := observe_with S B V
  have hu := forecast_product hn hp hq h hf ht hv
  have hs := full_square (R.conditioned Z.cells) (S.conditioned Y.cells) h A
  refine ⟨hu.integrable hs.first.choose_spec,?_⟩
  have he := hg.mixed hn Z Y A (mark_abs E) (mark_abs B) hz hy
  rw [h] at he
  have hm := hu.on_event hs (Loeb.box E B)
  simp only [corr_box] at hm
  have hr : (R.conditioned Z.cells) = Z.forecasts := rfl
  have hv : (S.conditioned Y.cells) = Y.forecasts := rfl
  rw [hr,hv] at hm
  have hl := he.add hm
  simpa only [sub_add_cancel,zero_add,corr_box] using hl

end Subthree.Frob.Lists
