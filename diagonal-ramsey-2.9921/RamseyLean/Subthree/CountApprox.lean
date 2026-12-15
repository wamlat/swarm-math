import Subthree.CountTerms

/-! Approximate any member of the generated space with a single
partition, even for a fixed finite collection of desired kernels. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
open Overlaps Labels Observe
namespace Padded
variable {W V : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (J i)] {μ : ∀ i, Weights (W i)}

variable [∀ i, DecidableEq (W i)] {P Q : Partition W n}

lemma finite_span (hn : Tendsto n U atTop) (P : Partition W n)
    {x : Space (Mats W W)} (hx : x ∈ Submodule.span ℝ (indicators μ J n)) :
    ∃ Q : Partition W n, Q.Finer P ∧ x ∈ Submodule.span ℝ (terms μ J Q) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Q,hq,ht⟩ := of_factor hn P hx
    exact ⟨Q,hq,Submodule.subset_span ht⟩
  | zero => exact ⟨P,P.refl,Submodule.zero_mem _⟩
  | add x y _ _ ha hb =>
    obtain ⟨X,hx,hu⟩ := ha
    obtain ⟨Y,_,hv⟩ := hb
    exact ⟨X.merge Y,(X.merge_left Y).trans hx,Submodule.add_mem _
      (Submodule.span_mono (finer hn (X.merge_left Y)) hu)
      (Submodule.span_mono (finer hn (X.merge_right Y)) hv)⟩
  | smul c x _ h =>
    obtain ⟨Q,hq,ht⟩ := h
    exact ⟨Q,hq,Submodule.smul_mem _ c ht⟩

theorem count_approx (hn : Tendsto n U atTop) (P : Partition W n)
    {x : Space (Mats W W)} (hx : x ∈ Generator.generated (family μ J n))
    {ε : ℝ} (he : 0 < ε) :
    ∃ Q : Partition W n, Q.Finer P ∧ ∃ y ∈ Submodule.span ℝ (terms μ J Q), dist x y < ε := by
  rw [indicator_equivalence] at hx
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx _ he
  obtain ⟨Q,hq,ht⟩ := finite_span hn P hy
  exact ⟨Q,hq,y,ht,hd⟩

theorem common_counts (hn : Tendsto n U atTop) (P : Partition W n)
    {B : Type} [Fintype B] (x : B → Space (Mats W W))
    (hx : ∀ j, x j ∈ Generator.generated (family μ J n)) {ε : ℝ} (he : 0 < ε) :
    ∃ Q : Partition W n, Q.Finer P ∧
      ∀ j, ∃ y ∈ Submodule.span ℝ (terms μ J Q), dist (x j) y < ε := by
  choose T _ h using fun j => count_approx hn P (hx j) he
  obtain ⟨Q,hq,hT⟩ := P.finite univ T
  refine ⟨Q,hq,fun j => ?_⟩
  obtain ⟨y,hy,hd⟩ := h j
  exact ⟨y,Submodule.span_mono (finer hn (hT j (mem_univ _))) hy,hd⟩

end Padded
end Subthree.Frob
