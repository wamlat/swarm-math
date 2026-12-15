import Subthree.ResponseError

/-! Spectral truncation of the weighted label matrix. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Signs
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {R : W → V → ℝ} {X : Matrix W I ℝ}
  {s a b c d u η : ℝ}
variable {f : W → I → ℝ} {n k : ℕ} {C : ℝ}
variable {B : ℝ} {g : V → I → ℝ}
variable {δ M : ℝ}

theorem list_cut (hf : Family μ f n k C) (ha : 0 < a) :
    ∃ X : Matrix W I ℝ, Op X (a/√(n:ℝ)) ∧
      (n:ℝ)⁻¹ * ‖X - rows μ f‖^2 ≤ massBound k C/a^2 := by
  classical
  have hn : 0 < (n:ℝ) := by exact_mod_cast hf.power
  obtain ⟨P,_,hp,he⟩ := fourth_cut (rows μ f) (sq_nonneg (a/√(n:ℝ)))
  rw [Real.sqrt_sq (by positivity)] at hp
  refine ⟨_,hp,?_⟩
  rw [div_pow,Real.sq_sqrt hn.le] at he
  rw [le_div_iff₀' (by positivity),← mul_assoc,← div_eq_mul_inv]
  exact he.trans (gram_energy hf)

omit [Fintype I] in
lemma signal_matrix (μ : Weights W) (ν : Weights V) (R : W → V → ℝ) (f : W → I → ℝ) :
    rows ν (signal μ R f) = -((encode μ ν R)ᵀ * rows μ f) := by
  rw [← response_rows,response_matrix]

end Subthree.Frob
