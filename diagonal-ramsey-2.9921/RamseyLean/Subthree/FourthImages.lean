import Subthree.ProjectedFourth

/-! Transport of fourth moments through a bounded change of coordinates. -/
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


variable {H : ℝ} {F : Matrix I I ℝ} {G : Matrix J J ℝ}
namespace Middle
open Quad (kron kron_transpose)
variable {A : Matrix (I × J) K ℝ} {R₀ S₀ : Matrix K K ℝ}
  {P' : Matrix I I ℝ} {Q' : Matrix J J ℝ}
  {h κ σ ζ : ℝ} {t : Finset L} {k m : ℕ}

def Fourth (μ : Weights W) (z : W → Vec K) (n C : ℝ) :=
  ∀ {L : Type} [Fintype L] (T : Matrix L K ℝ) {a : ℝ}, 0 < a →
    Op T (√a) → ‖T‖^2 ≤ a*n → μ.mean (fun i => ‖T*z i‖^4) ≤ C*a^2

lemma fourth_image (hx : Projected μ x n q) {g : Matrix K I ℝ}
    (hg : Op g H) (hH : 0 < H) :
    Fourth μ (projectRows g x) n (fourthPrice q*H^4) := by
  intro L _ T a ha ho ht
  have hu : Op (T*g) (√(a*H^2)) := by
    rw [Real.sqrt_mul ha.le,Real.sqrt_sq hH.le]
    exact Op.trans ho (by positivity) hg
  have hv : ‖T*g‖^2 ≤ a*H^2*n := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (Op.right hg hH.le T) 2).trans ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left ht (sq_nonneg H)).trans_eq (by ring)
  have hh := scaled_fourth hx (by positivity) hu hv
  simp only [projectRows,Matrix.mul_assoc] at hh ⊢
  exact hh.trans_eq (by ring)


end Middle

end Localize

end Residual

end Subthree.Frob
