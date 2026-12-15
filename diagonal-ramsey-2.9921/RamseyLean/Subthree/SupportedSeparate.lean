import Subthree.SeparateProducts

/-! A separate tensor supported on the two sets of factors belongs to their closed product span. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Sep
variable {P : VectorSpace I → Prop} {Q : VectorSpace J → Prop}
  {v : Space (Mats I J)}

lemma Supported.zero (hs : Supported P Q v) (hv : v ∈ separate I J)
    (ho : v ∈ (products P Q)ᗮ) : v = 0 := by
  obtain ⟨Z,rfl⟩ := representative v
  obtain ⟨A,hA⟩ := as_multiplier Z
  have ht (x : VectorSpace I) (hx : P x) (y : VectorSpace J) :
      ⟪rankOne x y,image Z⟫ = 0 := by
    let b := (A.adj.left ScalarIndex).sectionMap x
    have hb : misses Q b := by
      intro a ha
      rw [show ⟪image b,image a⟫ = _ from (rank_eval_adj Z A hA x a).symm]
      exact (Submodule.mem_orthogonal _ _).mp ho _ (member hx ha)
    have hz := hs x b (.inr hb)
    rw [rank_eval_adj _ A hA] at hz
    have he : image b = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp hz
    rw [rank_eval_adj _ A hA,he,inner_zero_left]
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  apply separate_test.mp hv
  intro x y
  let a := (A.left ScalarIndex).sectionMap y
  have ha : misses P a := by
    intro b hb
    rw [real_inner_comm]
    exact (rank_eval Z A hA b y).symm.trans (ht b hb y)
  have hz := hs a y (.inl ha)
  rw [rank_eval _ A hA] at hz
  have he : image a = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp hz
  rw [rank_eval _ A hA,he,inner_zero_right]

theorem Supported.mem (hs : Supported P Q v) (hv : v ∈ separate I J) : v ∈ products P Q := by
  let w := (products P Q).starProjection v
  have hw : w ∈ products P Q := (products P Q).starProjection_apply_mem _
  have hu : Supported P Q (v-w) := by
    intro x y h
    rw [inner_sub_right,hs x y h,supported_of_mem hw x y h,sub_zero]
  have ho : v-w ∈ (products P Q)ᗮ :=
    (Submodule.mem_orthogonal' _ _).mpr fun _ hx => Submodule.starProjection_inner_eq_zero _ _ hx
  have he := hu.zero (Submodule.sub_mem _ hv (sub_separate hw)) ho
  exact (sub_eq_zero.mp he).symm ▸ hw

end Sep
end Subthree.Frob
