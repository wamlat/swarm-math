import Subthree.WordPairError

/-! Transfer the test to the fixed forecast on the partition belonging to a count term. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells Loeb
variable {S : Lists W L n} {G : ∀ i, L i → L i → Prop}
  {μ : ∀ i, Weights (W i)} [∀ i, DecidableEq (W i)]
  {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {a : ∀ i, I i → L i} {b : ∀ i, J i → L i}

variable {f g : ∀ i, W i → I i → ℝ} {K : ∀ i, I i → W i → W i → ℝ}
  {H D : ∀ i, W i → W i → ℝ}

omit [∀ i, DecidableEq (W i)] in
lemma PairTest.transfer (hp : PairTest μ f g K H)
    (hs : Square (draws μ) (fun i w => matchesAt (f i) (g i) w.1 w.2))
    (he : Tendsto (fun i => (draws μ i).mean (fun w => (H i w.1 w.2 - D i w.1 w.2)^2))
      U (𝓝 0)) :
    PairTest μ f g K D := by
  have hz := Tendsto.add hp (pair_error μ (H := fun i x y => H i x y - D i x y) hs he)
  rw [add_zero] at hz
  apply hz.congr'
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [← onHits_add]
  simp only [sub_add_sub_cancel]

theorem PairTest.forecast {P Q : Partition W n} (T : Prefix.CountTerm μ n)
    (hn : Tendsto n U atTop) (ha : P.Finer T.part) (hb : Q.Finer T.part)
    (hs : Square (draws μ) (fun i w => matchesAt (f i) (g i) w.1 w.2))
    (hp : PairTest μ f g K (T.left.forecastKernel T.right P Q)) :
    PairTest μ f g K (T.left.forecastKernel T.right T.part T.part) := by
  apply hp.transfer hs
  have he := forecast_error_pair hn ((T.good true).finer ha) ((T.good false).finer hb)
    T.same (T.good true) (T.good false)
  rw [T.data.law true] at he
  exact he

end Subthree.Frob.Lists
