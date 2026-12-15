import Subthree.ListGenerator

/-! A single approximable coefficient Gram matrix is sufficient
to prove that the product is fixed by the projection. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma single_clip (T : Matrix I J ℝ) (S B : Matrix K J ℝ)
    {F : Matrix J J ℝ} {c t d : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hf : Op F (c/t)) (hb : Op B (d/√t)) :
    ∃ V : Matrix I K ℝ, Op V (√(2*c)*d/t) ∧
      ‖T*Sᵀ-V‖ ≤ √(2*‖Tᵀ*T-F‖*‖Sᵀ*S‖) + √(2*c)/√t * ‖B-S‖ := by
  obtain ⟨A,ha,_,he⟩ := clip T (by positivity) hf
  rw [← mul_div_assoc,Real.sqrt_div (by positivity)] at ha
  refine ⟨A*Bᵀ,op_product (Real.sqrt_nonneg _) ht ha (Op.transpose hb (by positivity)),?_⟩
  have h : T*Sᵀ-A*Bᵀ = (T-A)*Sᵀ + A*(S-B)ᵀ := by
    rw [Matrix.sub_mul,Matrix.transpose_sub,Matrix.mul_sub]; abel
  rw [h]
  apply (norm_add_le _ _).trans
  refine add_le_add (Real.le_sqrt_of_sq_le ?_) ?_
  · exact (cross_bound _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  exact (ha _).trans_eq (by rw [Matrix.frobenius_norm_transpose,norm_sub_rev])

end Subthree.Frob
end
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Generator

theorem single_gram (A : Generator I J n) (B : Generator K J n)
    (hn : Tendsto n U atTop) (ha : Approximable n (gram A.T)) :
    project n (image (A.pair B)) = image (A.pair B) := by
  apply (fixed_iff _).mpr
  intro ε he
  have hb := B.nn
  let δ := (ε/2)^2/(2*(B.C+1))
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨c,hc,hf⟩ := ha _ hd
  have hu := allowance_limit.mul_const (√(2*c)*B.C)
  rw [zero_mul] at hu
  obtain ⟨m,hm⟩ := (hu.eventually (ge_mem_nhds (half_pos he))).exists
  have hp := level_pos m
  refine ⟨√(2*c)*level m,by positivity,?_⟩
  filter_upwards [hf,B.fourth,B.tail hn m,hn.eventually (eventually_gt_atTop (0:ℕ))]
    with i hi hj ht hi'
  obtain ⟨F,hF,hE⟩ := hi
  obtain ⟨V,hV,h⟩ := single_clip (A.T i) (B.T i) ((B.trunc m).T i)
    hc (Nat.cast_nonneg _) hp.le hF (B.truncated m i)
  refine ⟨V,hV,h.trans ((add_le_add ?_ ?_).trans_eq (add_halves ε))⟩
  · apply (Real.sqrt_le_iff).mpr
    refine ⟨(half_pos he).le,?_⟩
    calc
      _ ≤ 2*δ*(B.C+1) := mul_le_mul
        (mul_le_mul_of_nonneg_left hE (by norm_num))
        (hj.trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _) (by positivity)
      _ = (ε/2)^2 := by unfold δ; field_simp
  apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ √(2*c)/√(n i:ℝ))).trans
  have hs : 0 < √(n i:ℝ) := by positivity
  exact le_trans (le_of_eq (by field_simp)) hm

end Generator
end Subthree.Frob
