import Subthree.SubsetBudget

/-! Convert the exponential projection bound into a fourth moment at an arbitrary positive scale. -/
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

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

variable {F : Matrix I I ℝ} {G : Matrix J J ℝ}

variable {m : ℕ} {L₁ : Fin m → Matrix I I ℝ} {L₂ : Fin m → Matrix J J ℝ}

variable {v v' : Fin m → W → Vec I} {e e' : Fin m → W → Vec J}

variable {y' : W → Vec J}

variable {H : ℝ} {N : Matrix W W ℝ} {Z : Matrix W I ℝ}

namespace Middle
variable {A : Matrix (I × J) K ℝ} {R₀ S₀ : Matrix K K ℝ}
  {P' : Matrix I I ℝ} {Q' : Matrix J J ℝ}
  {h κ σ ζ : ℝ} {t : Finset L} {k : ℕ}

def fourthPrice (q : ℝ) := Weighted.momentBound q (exp 1) 2

lemma fourthPrice_pos (hq : 0 < q) : 0 < fourthPrice q := by
  unfold fourthPrice Weighted.momentBound
  positivity

lemma unit_fourth (hx : Projected μ x n q) {A : Matrix J I ℝ}
    (ho : Op A 1) (hn : ‖A‖^2 ≤ n) :
    μ.mean (fun i => ‖A*x i‖^4) ≤ fourthPrice q := by
  have he : μ.mean (fun i => exp (q*|‖A*x i‖^2|)) ≤ exp 1 := by
    simpa only [abs_sq] using hx.estimate ho hn
  simpa only [fourthPrice,show 4 = 2*2 by rfl,pow_mul,abs_sq] using
    Weighted.moment_of_exp hx.positive (f := fun i => ‖A*x i‖^2) he 2

lemma scaled_fourth (hx : Projected μ x n q) {A : Matrix J I ℝ}
    (ha : 0 < a) (ho : Op A (√a)) (hn : ‖A‖^2 ≤ a*n) :
    μ.mean (fun i => ‖A*x i‖^4) ≤ fourthPrice q * a^2 := by
  have hp := Real.sqrt_pos.mpr ha
  let Y := (√a)⁻¹ • A
  have hu : Op Y 1 := by
    intro K _ X
    simpa only [Y,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne'] using
      Op.smul ho (√a)⁻¹ X
  have hl : ‖Y‖^2 ≤ n := by
    unfold Y
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      inv_pow,Real.sq_sqrt ha.le,inv_mul_le_iff₀ ha]
    exact hn
  have he := unit_fourth hx hu hl
  conv_lhs => rw [show A = (√a) • Y from (smul_inv_smul₀ hp.ne' _).symm]
  simp only [Matrix.smul_mul,norm_smul,Real.norm_eq_abs,abs_of_pos hp,mul_pow,
    show (√a)^4 = a^2 by rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt ha.le],
    Weights.mean_scale]
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq (mul_comm _ _)


end Middle

end Localize

end Residual

end Subthree.Frob
