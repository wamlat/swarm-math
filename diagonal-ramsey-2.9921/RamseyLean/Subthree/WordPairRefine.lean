import Subthree.WordPairLimit

/-! Both observations in the two-slot estimate can refine any given small partition. -/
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

lemma observe_finer [∀ i, DecidableEq (L i)] (R : Lists W L n) (T : Partition W n) :
    ∃ Z : Observation R, Z.cells.Finer T := by
  obtain ⟨b,hb,hs⟩ := T.size_bound
  obtain ⟨Y,hy,_⟩ := R.observe T.part hb hs
  refine ⟨Y,?_⟩
  filter_upwards [Y.accurate] with i hi
  have he := hi.finer
  rw [hy] at he
  exact he

def PairTest (μ : ∀ i, Weights (W i)) (f g : ∀ i, W i → I i → ℝ)
    (K : ∀ i, I i → W i → W i → ℝ) (H : ∀ i, W i → W i → ℝ) :=
  Tendsto (fun i => onHits (μ i) (f i) (g i)
    (fun l x y => K i l x y - H i x y)) U (𝓝 0)

theorem Relation.pair_finer [∀ i, DecidableEq (L i)]
    (hg : Relation R S G) (hn : Tendsto n U atTop)
    (h : S.μ = R.μ) (hs : ∀ i l r, G i l r → G i r l)
    (ha : ∀ i, Function.Injective (a i)) (hb : ∀ i, Function.Injective (b i))
    (T : Partition W n) :
    ∃ P Q : Partition W n, P.Finer T ∧ Q.Finer T ∧
      PairTest R.μ (R.reindexAt a) (S.reindexAt a)
        (fun i => permittedCount (G i) (a i) (b i) (R.f i) (S.f i))
        (projectedPair R.μ R S b P Q) := by
  obtain ⟨Z,hz⟩ := R.observe_finer T
  obtain ⟨Y,hy⟩ := S.observe_finer T
  exact ⟨Z.cells,Y.cells,hz,hy,hg.word_pair hn h hs ha hb Z Y⟩

end Subthree.Frob.Lists
