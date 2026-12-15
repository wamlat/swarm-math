import Subthree.BoundedColumn

/-! The part removed by projection is a limit of finite sums of products of bounded functions on the original probability spaces. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Quad
open Overlaps Tensor

variable {V W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {x y : ∀ i, W i → Vec (I i)}

lemma square_supported {A B : Generator W (IJ I) n}
    (ha : A ∈ family μ I n) (hb : B ∈ family μ I n) :
    Sep.Supported (Light μ) (Light μ) (image (A.pair B)) := by
  obtain ⟨x,hx,he⟩ := ha
  obtain ⟨y,hy,hf⟩ := hb
  obtain ⟨D,hd⟩ := as_multiplier (A.pair B)
  have h (i : ℕ) : D.T i = features (μ i) (x i) (x i) * (features (μ i) (y i) (y i))ᵀ := by
    rw [hd]
    change A.T i * (B.T i)ᵀ = _
    rw [he,hf]
    rfl
  have g (i : ℕ) : D.adj.T i = features (μ i) (y i) (y i) * (features (μ i) (x i) (x i))ᵀ := by
    change (D.T i)ᵀ = _
    rw [h,Matrix.transpose_mul,Matrix.transpose_transpose]
  intro a b hs
  rcases hs with hs|hs
  · rw [rank_eval _ D hd]
    exact hs _ (hx.light hy D h b)
  rw [rank_eval_adj _ D hd,real_inner_comm]
  exact hs _ (hy.light hx D.adj g a)

theorem removed_bounded [∀ i, DecidableEq (I i)] (hn : Tendsto n U atTop)
    {A B : Generator W (IJ I) n} (ha : A ∈ family μ I n) (hb : B ∈ family μ I n) :
    image (A.pair B) - project n (image (A.pair B)) ∈ Sep.products (Light μ) (Light μ) := by
  apply Sep.Supported.mem _ (removed hn ha B)
  intro a b hs
  rw [inner_sub_right,square_supported ha hb a b hs,← project_inner,rankOne_zero hn,
    inner_zero_left,sub_zero]

lemma bounded_read {a b : VectorSpace W} (ha : Light μ a) (hb : Light μ b) :
    ∃ f g : Mask W, ∃ z : Seq (Mats W W), image z = rankOne a b ∧
      ∀ᶠ i in U, z.val i = encode (μ i) (μ i) (fun w v => f.f i w * g.f i v) := by
  obtain ⟨f,hf⟩ := ha.function
  obtain ⟨g,hg⟩ := hb.function
  refine ⟨f,g,Ultra.Seq.mk _ (controlled_product (vector_control a) (vector_control b)),rfl,?_⟩
  filter_upwards [hf,hg] with i hi gi
  change a.val i * (b.val i)ᵀ = _
  ext w v
  simp only [Matrix.mul_apply,Fintype.sum_unique,Matrix.transpose_apply,encode,Matrix.of_apply]
  rw [hi,gi,mul_mul_mul_comm]

end Quad
end Subthree.Frob
