import Subthree.PivotColumnTest

/-! Fourth Gram moments under independent products, sums and extra constant coordinates. -/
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

namespace Pivot
open Retain
variable {H G : Type} [Fintype H] [Fintype G]
  {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix K W ℝ} {e : I × J ≃ L}

lemma paired_fourth (μ : Weights W) (x : W → Vec I) (y : W → Vec J)
    (e : I × J ≃ L) :
    ‖(analysis μ (paired e x y))ᵀ * analysis μ (paired e x y)‖^2 ≤
      gramMoment μ x 4 + gramMoment μ y 4 := by
  rw [gram_of_paired,gramMoment,gramMoment,← Weights.avg_add]
  apply μ.avg_mono
  intro i j
  nlinarith only [sq_nonneg (kernel x i j^2 - kernel y i j^2),
    sq_nonneg (kernel x i j^2),sq_nonneg (kernel y i j^2)]

lemma paired_unit (μ : Weights W) (x : W → Vec I) (v : Vec J) (hv : ‖v‖ = 1)
    (e : I × J ≃ L) (p : ℕ) :
    gramMoment μ (paired e x (fun _ => v)) p = gramMoment μ x p := by
  simp only [gramMoment,paired,kernel,box_inner,real_inner_self_eq_norm_sq,hv,one_pow,mul_one]

lemma fourth_add (μ : Weights W) (x z : W → Vec I) :
    gramMoment μ (fun w => x w + z w) 4 ≤
      768 * (gramMoment μ x 4 + gramMoment μ z 4) := by
  have he (i j : W) : ⟪x i + z i,x j + z j⟫^4 ≤
      256 * ((⟪x i,x j⟫^4+⟪z i,x j⟫^4)+(⟪x i,z j⟫^4+⟪z i,z j⟫^4)) := by
    rw [inner_add_right,inner_add_left,inner_add_left]
    apply (Slots.even_add _ _ 2).trans
    have h := add_le_add (Slots.even_add ⟪x i,x j⟫ ⟪z i,x j⟫ 2)
      (Slots.even_add ⟪x i,z j⟫ ⟪z i,z j⟫ 2)
    exact (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^(2*2))).trans_eq (by ring)
  have ha := μ.avg_mono he
  simp only [Weights.avg_add,Weights.avg_scale] at ha
  have hab := Slots.mixed_power μ x z 4
  have hba := Slots.mixed_power μ z x 4
  simp only [gramMoment,kernel] at hab hba ⊢
  linarith only [ha,hab,hba]


end Pivot

end Residual

end Subthree.Frob
