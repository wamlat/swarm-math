import Subthree.SeparateGram

/-! An approximation by bounded operators plus finite sums of
separate products suffices. The number of summands and the operator
bound may both depend on the desired accuracy. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

lemma Test.kill_ops {z : Space (Mats I J)} (hz : Test n z) {v : Space (Mats I J)}
    (hv : v ∈ ops n I J) : ⟪v,z⟫ = 0 := by
  rw [← project_ops hv,project_inner,hz.kernel,inner_zero_right]

lemma Test.kill_separate {z : Space (Mats I J)} (hz : Test n z) {v : Space (Mats I J)}
    (hv : v ∈ separate I J) : ⟪v,z⟫ = 0 :=
  separate_test.mp hv _ hz.rank

lemma Test.kill_approx {z : Space (Mats I J)} (hz : Test n z) {v : Space (Mats I J)}
    (hv : ∀ ε : ℝ, 0 < ε → ∃ u ∈ ops n I J, ∃ w ∈ separate I J, dist v (u+w) ≤ ε) :
    ⟪v,z⟫ = 0 := by
  have hs : IsClosed {x : Space (Mats I J) | ⟪x,z⟫ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  apply hs.closure_eq.subset
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨u,hu,w,hw,h⟩ := hv _ (half_pos he)
  refine ⟨u+w,?_,h.trans_lt (half_lt_self he)⟩
  change ⟪u+w,z⟫ = 0
  rw [inner_add_left,hz.kill_ops hu,hz.kill_separate hw,add_zero]

lemma separate_sum {D : Type} [Fintype D] (x : D → VectorSpace I) (y : D → VectorSpace J) :
    ∑ i, rankOne (x i) (y i) ∈ separate I J := by
  rw [separate_test]
  intro z hz
  rw [sum_inner]
  exact sum_eq_zero fun _ _ => hz _ _

theorem Generator.gram_cut (A : Generator I J n) (B : Generator K J n)
    (hn : Tendsto n U atTop)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ u ∈ ops n J J, ∃ r : ℕ, ∃ x y : Fin r → VectorSpace J,
      dist A.coefficient (u + ∑ j, rankOne (x j) (y j)) ≤ ε) :
    image (A.pair B) - project n (image (A.pair B)) ∈ separate I K := by
  apply (separate_iff hn).mpr
  apply A.product_transfer
  intro z hz
  apply hz.kill_approx
  intro ε he
  obtain ⟨u,hu,r,x,y,h⟩ := ha ε he
  exact ⟨u,hu,_,separate_sum x y,h⟩

end Subthree.Frob
