import Subthree.DropProduct

/-! Sum the truncation costs over all blocks and control the absolute kernel pointwise. -/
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

def joint (v : Fin m → W → Vec I) (e : Fin m → W → Vec J) (i k : W) :=
  ∑ j, kernel (v j) i k * kernel (e j) i k

def totalToll (v : Fin m → W → Vec I) (i k : W) := ∑ j, toll (v j) i k

omit [Fintype W] in
lemma joint_abs (v : Fin m → W → Vec I) (e : Fin m → W → Vec J) (i k : W) :
    |joint v e i k| ≤ squares v i k + squares e i k := by
  unfold joint squares
  rw [← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  simpa only [one_mul] using weighted_product (u := kernel (v j) i k)
    (v := kernel (e j) i k) (B := 1) (t := 1) (by norm_num)

omit [Fintype W] in
lemma squares_drop (hv : ∀ j, Drop (v j) (v' j) B) (i k : W) :
    squares v' i k ≤ squares v i k :=
  sum_le_sum fun j _ => (hv j).kernel_sq i k

omit [Fintype W] in
lemma joint_drop (hv : ∀ j, Drop (v j) (v' j) B)
    (he : ∀ j, Drop (e j) (e' j) B) (hb : 0 ≤ B) (i k : W) :
    B*|joint v e i k-joint v' e' i k| ≤ totalToll v i k + totalToll e i k := by
  unfold joint totalToll
  rw [← sum_sub_distrib,← sum_add_distrib]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hb).trans
  rw [mul_sum]
  exact sum_le_sum fun j _ => drop_product (hv j) (he j) hb i k


end Localize

end Residual

end Subthree.Frob
