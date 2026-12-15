import Subthree.RootedConvergence

/-! A finite scalar approximation whose squared error is controlled by a fourth moment. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells

lemma quantize {δ : ℝ} (hd : 0 < δ) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ x : ℝ, ∃ y ∈ S, (x-y)^2 ≤ δ*(1+x^4) := by
  obtain ⟨S,_,hf,hS⟩ := (isCompact_Icc (a := -√(δ⁻¹)) (b := √(δ⁻¹))).finite_cover_balls
    (Real.sqrt_pos.mpr hd)
  refine ⟨insert 0 S,hf.insert _,?_⟩
  intro x
  by_cases h : x^2 ≤ δ⁻¹
  · have hx := abs_le.mp (show |x| ≤ √(δ⁻¹) from
      Real.le_sqrt_of_sq_le (by rwa [sq_abs]))
    obtain ⟨y,hy,r⟩ := Set.mem_iUnion₂.mp (hS hx)
    rw [Metric.mem_ball,Real.dist_eq] at r
    refine ⟨y,Set.mem_insert_of_mem _ hy,?_⟩
    have hb := pow_le_pow_left₀ (abs_nonneg _) r.le 2
    rw [sq_abs,Real.sq_sqrt hd.le] at hb
    exact hb.trans (le_mul_of_one_le_right hd.le (le_add_of_nonneg_right (by positivity)))
  refine ⟨0,Set.mem_insert _ _,?_⟩
  have he := mul_le_mul_of_nonneg_left (le_of_not_ge h) hd.le
  rw [mul_inv_cancel₀ hd.ne'] at he
  have ht := mul_le_mul_of_nonneg_right he (sq_nonneg x)
  nlinarith only [ht,hd]

end Subthree.Frob.Tensor.Rooted
