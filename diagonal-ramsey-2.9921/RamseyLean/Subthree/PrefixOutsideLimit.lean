import Subthree.PrefixPairForecast

/-! The comparison for matches outside the group holds for any sublists in the initial segment. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable [∀ i, DecidableEq (W i)]

theorem outside_finer (B : Input μ n) (hn : Tendsto n U atTop) (h : r ≤ s)
    (j : Fin (s+1)) (p q : ∀ i, W i → Pos B r i → Prop) (T : Partition W n) :
    ∃ P Q : Partition W n, P.Finer T ∧ Q.Finer T ∧
      Lists.PairTest μ (restrictedRow B r true p) (restrictedRow B r false q)
        (outside B h j) ((B j.val).prediction P Q) := by
  have he := Lists.relation (lists B s true) (lists B s false) rfl hn
  obtain ⟨P,Q,hp,hq,ha⟩ := he.pair_sublists hn rfl
    (Lists.distinct_symm _ _) (a := fun i => embed B h i) (fun i => (embed B h i).injective)
    (coordinate_inj B j) p q T
  refine ⟨P,Q,hp,hq,?_⟩
  rw [← pair_prediction]
  exact ha

theorem outside_limit (B : Input μ n) (hn : Tendsto n U atTop) (h : r ≤ s)
    (j : Fin (s+1)) (p q : ∀ i, W i → Pos B r i → Prop) (T : CountTerm μ n)
    (hj : B j.val = T.data) :
    Lists.PairTest μ (restrictedRow B r true p) (restrictedRow B r false q)
      (outside B h j) (T.left.forecastKernel T.right T.part T.part) := by
  obtain ⟨P,Q,hp,hq,ha⟩ := outside_finer B hn h j p q T.part
  rw [hj] at ha
  exact Lists.PairTest.forecast T hn hp hq (restricted_square B r p q) ha

end Subthree.Frob.Prefix
