import Subthree.QuadraticImage

/-! Directional moments are stable under sums without any
independence between the two arrays. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {x y : W → Vec I} {n m k : ℕ} {K₁ K₂ C D : ℝ}

omit [Fintype I] [Fintype W] in
lemma Occupies.add (hx : Occupies x n k) (hy : Occupies y n m) :
    Occupies (fun w => x w + y w) n (k+m) := by
  classical
  obtain ⟨A,ha,hx⟩ := hx
  obtain ⟨B,hb,hy⟩ := hy
  refine ⟨A ∪ B,?_,?_⟩
  · rw [add_mul]
    exact (card_union_le _ _).trans (add_le_add ha hb)
  intro w j hj
  rw [mem_union,not_or] at hj
  simp [hx w j hj.1,hy w j hj.2]

lemma add_even (u v : W → ℝ) (s : ℕ) (μ : Weights W) :
    μ.mean (fun w => (u w + v w)^(2*s)) ≤
      4^s * (μ.mean (fun w => u w^(2*s)) + μ.mean (fun w => v w^(2*s))) := by
  rw [← Weights.mean_add,← Weights.mean_scale]
  apply μ.mean_mono
  intro w
  have he : Even (2*s) := ⟨s,two_mul _⟩
  apply he.add_pow_le.trans
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (he.pow_nonneg _) (he.pow_nonneg _))
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)

lemma SG.add (hx : SG μ x n k C) (hy : SG μ y n m D) :
    SG μ (fun w => x w + y w) n (k+m) (4*(C+D)) := by
  have hc := zero_le_one.trans hx.one
  have hd := zero_le_one.trans hy.one
  refine ⟨hx.power,by linarith [hx.one],hx.support.add hy.support,?_,?_⟩
  · intro w
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (x w) (y w)) 2).trans
    nlinarith [hx.length w,hy.length w,sq_nonneg (‖x w‖-‖y w‖)]
  intro v s
  by_cases hs : s = 0
  · simp [hs,Weights.mean_const]
  simp only [inner_add_left]
  apply (add_even _ _ _ _).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add (hx.directions v s) (hy.directions v s))
    (by positivity : 0 ≤ (4:ℝ)^s)).trans
  apply (mul_le_mul_of_nonneg_left (pow_add_pow_le (by positivity) (by positivity) hs)
    (by positivity : 0 ≤ (4:ℝ)^s)).trans_eq
  rw [← mul_pow]
  congr 1
  ring

end Quad
end Subthree.Frob
