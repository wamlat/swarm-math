import Subthree.BlockKernel

/-! Compare the two weighted kernels using only fourth moments and endpoint charges. -/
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

lemma compare_change {H R W W' X Y T : ℝ}
    (hc : H^2*|W-W'| ≤ T) (hw : |W| ≤ X+Y) (hw' : |W'| ≤ X+Y) :
    H*(R*W) ≤ H*(R*W') + T + (2*R^4+X^2+Y^2) := by
  have hh : |W-W'| ≤ 2*(X+Y) := (abs_sub _ _).trans ((add_le_add hw hw').trans_eq
    (two_mul _).symm)
  have he : |H*R| ≤ H^2 + R^2 := by
    simpa only [one_mul] using weighted_product (u := H) (v := R)
      (B := 1) (t := 1) (by norm_num)
  have ht := (le_abs_self (H*R*(W-W'))).trans_eq (abs_mul _ _)
  linarith only [ht,hc,mul_le_mul_of_nonneg_right he (abs_nonneg (W-W')),
    mul_le_mul_of_nonneg_left hh (sq_nonneg R),sq_nonneg (R^2-X),sq_nonneg (R^2-Y)]

omit [Fintype W] in
lemma weighted_drop {H : ℝ} (hv : ∀ j, Drop (v j) (v' j) (H^2))
    (he : ∀ j, Drop (e j) (e' j) (H^2)) (R : W → W → ℝ) (i k : W) :
    H*(R i k*joint v e i k) ≤ H*(R i k*joint v' e' i k) +
      (totalToll v i k + totalToll e i k) +
        (2*R i k^4+squares v i k^2+squares e i k^2) :=
  compare_change (joint_drop hv he (sq_nonneg _) i k) (joint_abs _ _ _ _)
    ((joint_abs _ _ _ _).trans (add_le_add (squares_drop hv _ _) (squares_drop he _ _)))


end Localize

end Residual

end Subthree.Frob
