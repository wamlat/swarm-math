import Subthree.FiniteQuadTransfer

/-! Removing the fourth-root scale gives a regular vector array with the required fourth moment. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {x y : W → Vec I} {n m k : ℕ} {K₁ K₂ C D : ℝ}

open Subthree.Frob.Quad.Partition

def scaleDown (n : ℕ) (x : W → Vec I) (w : W) := (√(√(n:ℝ)))⁻¹ • x w

omit [Fintype I] [Fintype W] in
lemma down_up (hn : 0 < n) (x : W → Vec I) :
    scaleUp n (scaleDown n x) = x := by
  funext i
  rw [scaleUp,scaleDown,smul_inv_smul₀ (by positivity)]

omit [Fintype I] [Fintype W] in
lemma down_support (h : Occupies x n k) : Occupies (scaleDown n x) n k := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS,fun w j hj => by simp [scaleDown,hs w j hj]⟩

omit [Fintype W] in
lemma scaled_gram (n : ℕ) (x : W → Vec I) (i j : W) :
    ⟪scaleUp n x i,scaleUp n x j⟫ = √(n:ℝ)*⟪x i,x j⟫ := by
  rw [scaleUp,scaleUp,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc,Real.mul_self_sqrt (by positivity)]

lemma scaled_moment (μ : Weights W) (n : ℕ) (x : W → Vec I) :
    gramMoment μ (scaleUp n x) 4 = (n:ℝ)^2 * μ.avg (fun i j => ⟪x i,x j⟫^4) := by
  have he : √(n:ℝ)^4 = (n:ℝ)^2 := by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt (by positivity)]
  simp only [gramMoment,kernel,scaled_gram,mul_pow,he,Weights.avg_scale]

lemma SG.fit (h : SG μ x n k C) :
    Fit μ (scaleDown n x) n C ((C^2*2)^2) := by
  have hn := h.power
  refine ⟨by positivity,fun i => ?_,?_⟩
  · have he := scale_length n (scaleDown n x) i
    rw [down_up hn] at he
    have hl := h.length i
    rw [he,mul_comm C] at hl
    apply le_of_sq_le_sq _ (zero_le_one.trans h.one)
    exact (le_of_mul_le_mul_left hl (by positivity)).trans (le_self_pow₀ h.one (by decide))
  rw [← scaled_moment,down_up hn]
  simpa using h.kernel 2

end Quad
end Subthree.Frob
