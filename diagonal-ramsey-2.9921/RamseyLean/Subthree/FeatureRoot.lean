import Subthree.FeatureEntropy

/-! A kernel with a column expansion has a positive square root and a finite coupling. -/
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

variable {Ω : Type} {H : Ω → W → ℝ} {e κ : W → ℝ} {γ : Ω → ℝ}

omit [Fintype W] in
lemma Expansion.symm (h : Expansion M H) : Mᵀ = M := by
  ext i j
  exact (h j i).unique (by simpa only [mul_comm] using h i j)

lemma Expansion.positive (h : Expansion M H) : M.PosSemidef := by
  classical
  obtain ⟨A,d,rfl⟩ := Subthree.Frob.axes M h.symm
  apply Ent.Normal.axes_positive
  intro i
  have he := h.axes.square i
  rw [Matrix.diagonal_apply_eq] at he
  exact he.nonneg (fun _ => sq_nonneg _)

lemma root_balanced (z : PositiveRoot M) (hm : ∀ i, M i i = μ.mass i) :
    Balanced μ z.S := by
  refine ⟨z.symm,fun i => ?_⟩
  conv_rhs => rw [← hm,← z.square,Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  rw [sq,← Matrix.transpose_apply z.S i j,z.symm]

lemma root_information (h : Expansion M H) (z : PositiveRoot M)
    (hm : ∀ i, M i i = μ.mass i)
    (hg : ∀ o, 0 < γ o) (ht : HasSum γ r)
    (hc : ∀ i, HasSum (fun o => H o i^2*(-log (γ o))) (κ i)) :
    information μ z.S ≤ (∑ i, κ i)+r := by
  classical
  obtain ⟨A,d,he⟩ := axes z.S z.symm
  have hb := root_balanced z hm
  rw [← he] at hb ⊢
  apply hb.spectral_info.trans
  have hm' : A.mat (fun i => d i^2) = M := by
    simp only [sq,A.mul,he,z.square]
  rw [← hm'] at h
  exact h.entropy hg ht hc


end Coupling

end Subthree.Frob
