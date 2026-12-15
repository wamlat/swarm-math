import Subthree.ResponseExponential

/-! At the original graph scale both the row and column response satisfy uniform prior estimates. -/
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

lemma raw_prior (h : Weighted.Input μ ν T n r u η c) :
    Prior μ (raw ν T r) n ((2/c)^2) (Weighted.cost u η c)
      (tailRate u η c) (2*Weighted.rowBudget u η) := by
  apply (dominated_prior (x := raw ν T r) h _).1
  rw [raw_gram ν T (h.power.trans_le h.low).le,sub_self]
  exact Matrix.PosSemidef.zero

theorem response_prior (h : Weighted.Input μ ν T n r u η c) :
    Prior ν (response μ (raw ν T r) T) n (Weighted.cost u η c*(2/c)^2) (Weighted.cost u η c ^ 2)
      (tailRate u η c / Weighted.cost u η c) (2*(2*exp 1)) := by
  have hb := h.budget
  have hr := (h.power.trans_le h.low).le
  have ho : Op (encode μ ν T)ᵀ (√(Weighted.cost u η c)) :=
    Op.transpose (encode_op h.op hb.le) (Real.sqrt_nonneg _)
  have he : response μ (raw ν T r) T =
      fun y => (encode μ ν T)ᵀ * raw μ (Weighted.flip T) r y := funext (response_raw _ _ _ _)
  refine ⟨h.power,by positivity,div_pos h.rate_pos hb,?_,?_,?_⟩
  · intro y
    rw [he]
    apply (pow_le_pow_left₀ (norm_nonneg _) (ho _) 2).trans
    rw [mul_pow,Real.sq_sqrt hb.le,mul_assoc,← real_inner_self_eq_norm_sq]
    apply mul_le_mul_of_nonneg_left _ hb.le
    change kernel (raw μ (Weighted.flip T) r) y y ≤ _
    rw [raw_gram μ _ hr]
    exact h.control.2.diag y
  · rw [sq,mul_div_assoc]
    exact response_variance (raw_prior h).variance h.op hb
  rw [he]
  apply image_exponential hb ho h.rate_pos.le
  rw [raw_gram μ _ hr]
  exact h.control.2.tail


end Residual

end Subthree.Frob
