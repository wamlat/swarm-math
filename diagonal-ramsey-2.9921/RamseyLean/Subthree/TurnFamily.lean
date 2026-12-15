import Subthree.CubicProduct

/-! Exchange the family index with the input coordinate, preserving all three flattening bounds. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

variable {A : K → Matrix J I ℝ}

def turn (A : K → Matrix J I ℝ) (i : I) : Matrix J K ℝ :=
  Matrix.of fun j k => A k j i

omit [Fintype J] [Fintype K] in
lemma turn_eval (A : K → Matrix J I ℝ) (v : Vec I) :
    linear (turn A) v = applyAll A v := by
  ext j k
  simp only [linear,turn,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,
    applyAll,Matrix.mul_apply,mul_comm (v _ ())]

omit [Fintype J] in
lemma turn_left (A : K → Matrix J I ℝ) : sumGram (turn A) = sumGram A := by
  ext i j
  simp only [sumGram,Matrix.sum_apply,Matrix.mul_apply,Matrix.transpose_apply,
    turn,Matrix.of_apply]
  exact sum_comm

omit [Fintype K] in
lemma turn_right (A : K → Matrix J I ℝ) :
    sumGram (fun i => (turn A i)ᵀ) = (table A)ᵀ * table A := by
  ext k l
  simp only [sumGram,Matrix.sum_apply,Matrix.mul_apply,Matrix.transpose_transpose,
    Matrix.transpose_apply,turn,Matrix.of_apply,table,Fintype.sum_prod_type]
  exact sum_comm

omit [Fintype I] in
lemma turn_gram (A : K → Matrix J I ℝ) :
    (table (turn A))ᵀ * table (turn A) = sumGram (fun k => (A k)ᵀ) := by
  ext i j
  simp only [sumGram,Matrix.sum_apply,Matrix.mul_apply,Matrix.transpose_transpose,
    Matrix.transpose_apply,turn,Matrix.of_apply,table,Fintype.sum_prod_type]
  exact sum_comm

lemma SplitBounds.turn_bounds (h : SplitBounds A n D K₁) : SplitBounds (turn A) n D K₁ := by
  refine ⟨?_,h.pos,by rw [turn_left]; exact h.left,?_,?_⟩
  · have hh : ‖table (turn A)‖^2 = ‖table A‖^2 := by
      rw [← trace_sumGram,turn_left,trace_sumGram]
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh).le.trans h.norm
  · rw [turn_right,sq]
    exact Op.trans (Op.transpose h.centre h.pos.le) h.pos.le h.centre
  have hh : Op ((table (turn A))ᵀ*table (turn A)) (K₁^2) := by rw [turn_gram]; exact h.right
  intro L _ X
  simpa only [Real.sqrt_sq h.pos.le] using Op.of_gram (sq_nonneg K₁) hh X

end Localize

end Residual

end Subthree.Frob
