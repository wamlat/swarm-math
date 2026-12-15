import Subthree.ScaleInterval

/-! The two elementary bounds for arbitrary divided differences.
There is no factorial in the normalized differences. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Span
variable (s : Span) {z : ℂ} {l : List ℝ}

def crude (z : ℂ) (n : ℕ) :=
  min (‖z‖*(‖z‖/s.D z)^n/((n:ℝ)+1)) (‖z‖*(‖z‖/s.E z)^n)

lemma norm_product {C v : ℝ} (hl : ∀ a ∈ l, a ∈ s.region)
    (hc : ∀ a ∈ s.region, ‖node z a v‖ ≤ C) :
    ‖product z l v‖ ≤ C^l.length := by
  induction l with
  | nil => simp [product]
  | cons a l ih =>
    rw [product_cons,norm_mul,List.length_cons,pow_succ,mul_comm (C^l.length)]
    have h := hc a (hl _ List.mem_cons_self)
    exact mul_le_mul h (ih (fun _ hx => hl _ (List.mem_cons_of_mem _ hx))) (norm_nonneg _)
      ((norm_nonneg _).trans h)

lemma mixed_E (hz : z.re ∈ Ico (0:ℝ) 1) (hl : ∀ a ∈ l, a ∈ s.region) :
    ‖mixed z l‖ ≤ ‖z‖*(‖z‖/s.E z)^l.length := by
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (f := fun v => z*product z l v)
    (C := ‖z‖*(‖z‖/s.E z)^l.length) (fun v hv => by
      rw [Set.uIoc_of_le zero_le_one] at hv
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (s.norm_product hl
        (fun _ ha => s.node_E hz ha (Ioc_subset_Icc_self hv))) (norm_nonneg _))
  simpa only [mixed,sub_zero,abs_one,mul_one] using he

lemma mixed_D (hz : z.re ∈ Ico (0:ℝ) 1) (hl : ∀ a ∈ l, a ∈ s.region) :
    ‖mixed z l‖ ≤ ‖z‖*(‖z‖/s.D z)^l.length/((l.length:ℝ)+1) := by
  let C := ‖z‖*(‖z‖/s.D z)^l.length
  have hi : Continuous (fun v : ℝ => C*v^l.length) := by fun_prop
  unfold mixed
  apply (intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
    (hi.intervalIntegrable 0 1)).trans_eq
  · rw [intervalIntegral.integral_const_mul,integral_pow,one_pow,zero_pow (by omega :
      l.length+1 ≠ 0),sub_zero,mul_one_div]
  apply Eventually.of_forall
  intro v hv
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left (s.norm_product hl
    (fun _ ha => s.node_D hz ha (Ioc_subset_Icc_self hv))) (norm_nonneg _)).trans_eq
  rw [mul_pow]
  unfold C
  ring

theorem mixed_bound (hz : z.re ∈ Ico (0:ℝ) 1) (hl : ∀ a ∈ l, a ∈ s.region) :
    ‖mixed z l‖ ≤ s.crude z l.length :=
  le_min (s.mixed_D hz hl) (s.mixed_E hz hl)

end Span

end Cells

end Sampling

end Subthree.Marginal.Extreme
