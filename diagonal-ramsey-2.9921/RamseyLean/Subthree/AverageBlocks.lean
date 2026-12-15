import Subthree.WeightedDrop

/-! Bound total endpoint cost using the covariance estimate and the number of ranges. -/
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

lemma sum_average (μ : Weights W) (f : K → W → W → ℝ) :
    μ.avg (fun i k => ∑ j, f j i k) = ∑ j, μ.avg (f j) := by
  simp only [Weights.avg_rows]
  rw [Flat.sum_mean μ (fun i j => μ.mean (f j i))]
  exact congrArg μ.mean (funext fun i => (Flat.sum_mean μ (fun k j => f j i k)).symm)

lemma Ranges.total_bound (h : Ranges μ x F L₁ n C) (hx : Bounds μ x n D)
    (hm : (m:ℝ) ≤ r*n) :
    μ.avg (totalToll (blocks x L₁)) ≤ r*D*(1+3*C^2) := by
  have hd := hx.pos
  have hn := hx.power
  have he (j : Fin m) :
      μ.avg (toll (blocks x L₁ j)) ≤ D/n*(1+3*C^2) :=
    toll_bound (hx.image (h.small j).proj.bound).variance (by positivity) (h.small j).fourth
  unfold totalToll
  rw [sum_average μ (fun j => toll (blocks x L₁ j))]
  apply (sum_le_sum fun j _ => he j).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq (by field_simp)

def jointTest (μ : Weights W) (x : W → Vec I)
    (v : Fin m → W → Vec I) (e : Fin m → W → Vec J) :=
  μ.avg fun i k => kernel x i k*joint v e i k

lemma jointTest_eq (μ : Weights W) (x : W → Vec I)
    (v : Fin m → W → Vec I) (e : Fin m → W → Vec J) :
    jointTest μ x v e = ∑ j, triple μ x (v j) (e j) := by
  simp only [jointTest,joint,mul_sum,triple]
  exact sum_average μ (fun j i k => kernel x i k*(kernel (v j) i k * kernel (e j) i k))


end Localize

end Residual

end Subthree.Frob
