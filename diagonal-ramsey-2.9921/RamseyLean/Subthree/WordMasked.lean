import Subthree.WordPowers

/-! Read a rectangle on finite rows and transfer its moment to the common space. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells MeasureTheory
variable {S : Lists W L n} {G : ∀ i, L i → L i → Prop}
  {μ : ∀ i, Weights (W i)} {F : Loeb.Point (Loeb.Pair W) → ℝ}

lemma corr_box (μ : ∀ i, Weights (W i)) (K : ∀ i, W i → W i → ℝ)
    (E F : Event W) (i : ℕ) :
    (Loeb.draws μ i).mean (Loeb.masked (Loeb.box E F) (paired K) i) =
      Samples.corr (μ i) (μ i) (K i) (mark E i) (mark F i) := by
  rw [Loeb.draws,Wick.squared_mean (μ i) (fun x y =>
    Loeb.masked (Loeb.box E F) (paired K) i (x,y)),Weights.avg_rows]
  simp only [Loeb.masked,Loeb.mark_box,paired,Samples.corr]

variable [∀ i, Nonempty (W i)]

lemma power_on (h : S.μ = R.μ) (hf : Loeb.Converges (Loeb.draws R.μ)
    (paired (R.matchKernel S)) F) (E A : Event W) (d : ℕ) :
    Tendsto (fun i => Samples.corr (R.μ i) (R.μ i)
      (fun x y => R.matchKernel S i x y ^ d) (mark E i) (mark A i)) U
      (𝓝 (∫ x in Loeb.lift (Loeb.box E A), F x ^ d ∂Loeb.pairLaw R.μ)) := by
  have ht : Loeb.Converges (Loeb.draws R.μ)
      (fun i w => paired (R.matchKernel S) i w ^ d) (fun x => F x ^ d) :=
    hf.mono fun _ hi => hi.pow d
  exact (ht.on_event (count_powers R S h d) (Loeb.box E A)).congr'
    (Eventually.of_forall (corr_box R.μ (fun i x y => R.matchKernel S i x y ^ d) E A))

end Subthree.Frob.Lists
