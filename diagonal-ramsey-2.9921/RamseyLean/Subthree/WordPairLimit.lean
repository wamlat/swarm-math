import Subthree.WordPairActual

/-! The two-slot estimate for any pair of injective label maps and any symmetric admissible relation. -/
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

def reindexAt (R : Lists W L n) (a : ∀ i, I i → L i) (i : ℕ) (x : W i) (l : I i) :=
  R.f i x (a i l)

def projectedPair (μ : ∀ i, Weights (W i)) (R S : Lists W L n)
    (b : ∀ i, J i → L i) (P Q : Partition W n) (i : ℕ) :=
  matchesAt (estimates (μ i) (P.part i) (R.reindexAt b i))
    (estimates (μ i) (Q.part i) (S.reindexAt b i))

theorem Relation.word_pair (hg : Relation R S G) (hn : Tendsto n U atTop)
    (h : S.μ = R.μ) (hs : ∀ i l r, G i l r → G i r l)
    (ha : ∀ i, Function.Injective (a i)) (hb : ∀ i, Function.Injective (b i))
    (Z : Observation R) (Y : Observation S) :
    Tendsto (fun i => onHits (R.μ i) (R.reindexAt a i) (S.reindexAt a i)
      (fun l x y => permittedCount (G i) (a i) (b i) (R.f i) (S.f i) l x y -
        projectedPair R.μ R S b Z.cells Y.cells i x y)) U (𝓝 0) := by
  have hh := hg.mixed hn Z Y (fun j i => twoSets (a i) (b i) j)
    (f := fun _ _ => 1) (g := fun _ _ => 1) (by simp) (by simp)
    (Eventually.of_forall fun _ _ _ _ => rfl) (Eventually.of_forall fun _ _ _ _ => rfl)
  simp only [classWords,fullWords,Observation.forecasts,h] at hh
  apply hh.congr'
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [word_observed _ (hs i) (ha i) (hb i),word_forecasts _ _ _ (ha i) (hb i)]
  exact (onHits_sub _ _ _ _ _).symm

end Subthree.Frob.Lists
