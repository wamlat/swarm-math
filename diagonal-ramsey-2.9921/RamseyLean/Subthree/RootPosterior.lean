import Subthree.GaussianCoupling

/-! Conditional laws of one coupled row given the other, with a default law at null rows. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

open Ent Observe
variable {x y : W → Vec I} {f : W → ℝ} {n m : ℕ}

def posterior (h : Balanced μ R) (i : W) : Weights W :=
  if hi : 0 < μ.mass i then
    ⟨fun j => R i j^2/μ.mass i,fun _ => by positivity, by
      rw [← sum_div,h.row,div_self hi.ne']⟩
  else μ

lemma posterior_mass (h : Balanced μ R) {i : W} (hi : 0 < μ.mass i) (j : W) :
    (posterior h i).mass j = R i j^2/μ.mass i := by
  simp [posterior,hi]

lemma factor (h : Balanced μ R) (i j : W) :
    μ.mass i*(posterior h i).mass j = R i j^2 := by
  rcases (μ.nonneg i).eq_or_lt with hi|hi
  · rw [← hi,zero_mul]
    exact le_antisymm (sq_nonneg _) ((single_le_sum (f := fun j => R i j^2)
      (fun _ _ => sq_nonneg _) (mem_univ j)).trans_eq ((h.row i).trans hi.symm))
  rw [posterior_mass h hi,mul_div_cancel₀ _ hi.ne']

lemma posterior_ac (h : Balanced μ R) (i : W) : AC (posterior h i) μ := by
  by_cases hi : 0 < μ.mass i
  · intro j hj
    have he := mul_pos hi hj
    rw [factor h] at he
    exact he.trans_le ((single_le_sum (f := fun i => R i j^2) (fun _ _ => sq_nonneg _)
      (mem_univ i)).trans_eq (h.col j))
  simpa [posterior,hi] using same μ

lemma posterior_mean (h : Balanced μ R) (f : W → ℝ) :
    μ.mean (fun i => (posterior h i).mean f) = μ.mean f := by
  simp only [Weights.mean,mul_sum,← mul_assoc,factor]
  rw [sum_comm]
  simp only [← sum_mul,h.col]

lemma posterior_joint (h : Balanced μ R) (F : W → W → ℝ) :
    μ.mean (fun i => (posterior h i).mean (F i)) =
      (coupling h).mean (fun i => F i.1 i.2) := by
  simp only [Weights.mean,mul_sum,← mul_assoc,factor,coupling,joint,Fintype.sum_prod_type]


end Coupling

end Subthree.Frob
