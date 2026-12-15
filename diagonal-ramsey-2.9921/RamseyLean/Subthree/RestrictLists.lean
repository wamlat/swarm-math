import Subthree.ListPacking

/-! Row restrictions only decrease the sizes, frequencies and
moment bounds of a fractional list. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Observe
namespace Padded

variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq J]
  {μ : Weights W} {n k m : ℕ} {C D : ℝ}

lemma dominated {f g : W → I → ℝ} (hf : Family μ f n k C)
    (h : ∀ w l, 0 ≤ g w l ∧ g w l ≤ f w l) : Family μ g n k C := by
  refine ⟨hf.power,hf.width,hf.constant,hf.size,fun w l => (h w l).1,
    fun w l => (h w l).2.trans (hf.one w l),?_,?_,?_⟩
  · exact fun l => (μ.mean_mono fun w => (h w l).2).trans (hf.rare l)
  · exact fun w => (sum_le_sum fun l _ => (h w l).2).trans (hf.length w)
  intro S hs p hp
  apply le_trans _ (hf.tails S hs p hp)
  exact μ.mean_mono fun w => pow_le_pow_left₀ (ps_nn (fun i l => (h i l).1) S w)
    (sum_le_sum fun l _ => (h w l).2) p

omit [Fintype J] in
lemma Form.restrict {A : Matrix W J ℝ} (h : Form μ A n k C)
    [DecidableEq W] (s : Finset W) :
    Form μ ((Matrix.diagonal (fun w => if w ∈ s then (1:ℝ) else 0))*A) n k C := by
  obtain ⟨I,_,u,f,hf,rfl⟩ := h
  let g (w : W) (l : I) := if w ∈ s then f w l else 0
  refine ⟨I,inferInstance,u,g,dominated hf ?_,?_⟩
  · intro w l
    unfold g
    split <;> simp [hf.nonneg]
  rw [← Matrix.mul_assoc]
  congr 1
  ext w l
  rw [Matrix.diagonal_mul]
  by_cases hw : w ∈ s <;> simp [hw,rows,g]

end Padded
end Subthree.Frob
end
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

variable [∀ i, DecidableEq (W i)]

theorem restricts : Generator.Restricts (family μ J n) := by
  intro s A h
  obtain ⟨k,C,hk⟩ := h
  have he : ∀ᶠ i in U, Form (μ i) ((Frob.indicator s).T i * A.T i) (n i) k C :=
    hk.mono fun i hi => hi.restrict (s i)
  obtain ⟨X,hx,hX⟩ := realize he
  exact ⟨X,hx,congrFun hX⟩

end Padded
end Subthree.Frob
