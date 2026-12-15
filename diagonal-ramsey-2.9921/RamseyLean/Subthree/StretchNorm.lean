import Subthree.StretchProjection

/-! The Frobenius cost after restriction uses only the operator bound on the isolated block. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

open Residual
variable {u v : W → Vec I} {G H : ℕ → ℝ} {p : ℕ} {N M L₀ : ℝ}

open Residual.Localize
variable {P Q : Matrix I I ℝ}

lemma front_norm (Z : Matrix L K ℝ) (e : I × J ≃ K) : ‖front Z e‖ = ‖Z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_square,norm_square,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro l _
  rw [← e.sum_comp,Fintype.sum_prod_type,sum_comm]
  rfl

variable [DecidableEq J]

omit [Fintype L] in
lemma front_stretch (Z : Matrix L K ℝ) (e : I × J ≃ K) (P : Matrix I I ℝ) :
    front (Z*stretch e P) e = front Z e * P := by
  ext ⟨l,j⟩ i
  change (Z*stretch e P) l (e (i,j)) = _
  rw [Matrix.mul_apply,← e.sum_comp,Fintype.sum_prod_type,Matrix.mul_apply]
  apply sum_congr rfl
  intro t _
  simp only [stretch_entry,mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,ite_true,
    front,Matrix.of_apply]

lemma stretch_size (h : Op (front Z e) c) (P : Matrix I I ℝ) :
    ‖Z*stretch e P‖ ≤ c*‖P‖ := by
  rw [← front_norm (Z*stretch e P) e,front_stretch]
  exact h P

lemma stretch_bound (h : Op Z c) (hc : 0 ≤ c) (e : I × J ≃ K) (hp : IsProj P) :
    Op (Z*stretch e P) c := by
  intro D _ X
  simpa only [mul_one] using Op.trans h hc (stretch_op e hp.bound) X

end Slots

end Subthree.Frob
