import Subthree.RegressorFourth

/-! Use Cauchy–Schwarz first over pairs of rows and then over blocks. -/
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

lemma Controlled.total_fourth (h : Controlled μ v n D B) :
    ∑ j, gramMoment μ (v j) 4 ≤ D^2 := by
  unfold gramMoment
  rw [← sum_average μ (fun j i k => kernel (v j) i k ^ 4)]
  apply le_trans _ h.overlap
  apply μ.avg_mono
  intro i k
  simp only [show 4 = 2*2 by rfl,pow_mul]
  exact sum_sq_le_sq_sum_of_nonneg fun _ _ => sq_nonneg _

lemma mixed_sum (μ : Weights W) (v : Fin m → W → Vec I) (e : Fin m → W → Vec J) :
    ∑ j, μ.avg (fun i k => kernel (v j) i k ^ 2 * kernel (e j) i k ^ 2) ≤
      √(∑ j, gramMoment μ (v j) 4) * √(∑ j, gramMoment μ (e j) 4) := by
  apply le_trans _ (Real.sum_sqrt_mul_sqrt_le univ
    (fun j => gram_nonneg μ (v j) 4) (fun j => gram_nonneg μ (e j) 4))
  apply sum_le_sum
  intro j _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (gram_nonneg _ _ _),Real.sq_sqrt (gram_nonneg _ _ _)]
  simpa only [show 4 = 2*2 by rfl,pow_mul,gramMoment] using
    Quad.Partition.square_cs μ (fun i k => kernel (v j) i k ^ 2)
      (fun i k => kernel (e j) i k ^ 2)

lemma small_total (hn : 0 < n) (hm : (m:ℝ) ≤ r*n) (hu : 0 ≤ u)
    (hv : ∀ j, n*gramMoment μ (v j) 4 ≤ u) :
    ∑ j, gramMoment μ (v j) 4 ≤ r*u := by
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sum]
  apply (sum_le_sum (s := univ) fun j _ => hv j).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hm hu).trans_eq (by ring)


end Localize

end Residual

end Subthree.Frob
