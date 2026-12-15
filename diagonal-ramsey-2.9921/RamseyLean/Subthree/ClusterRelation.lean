import Subthree.ClusterSize

/-! The natural match graph meets both separation requirements and the size bound for conditional factorization. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells MeasureTheory
variable {S : Lists W L n}

def larger (R S : Lists W L n) (i : ℕ) := peak (R.μ i) (R.f i) (S.f i) (n i)

def distinctGroups (R S : Lists W L n) (i : ℕ) := freePair (R.larger S i) (n i)

theorem relation [∀ i, DecidableEq (L i)] (R S : Lists W L n) (h : S.μ = R.μ)
    (hn : Tendsto n U atTop) : Relation R S (R.distinctGroups S) := by
  have hg := S.valid
  rw [h] at hg
  refine ⟨⟨R.k*2,?_⟩,?_,?_⟩
  · filter_upwards [R.valid,hg,hn.eventually (cutoff_barrier R.C),
      hn.eventually (cutoff_barrier S.C)] with i hi hj hc hd using hi.holes_le hj hc hd
  · filter_upwards [R.valid] with i hi
    exact fun l q hh => ((free_iff hi.power _ _ _ l q).mp hh).2.1
  rw [h]
  filter_upwards [R.valid] with i hi
  exact fun l q hh => ((free_iff hi.power _ _ _ l q).mp hh).2.2

end Subthree.Frob.Lists
