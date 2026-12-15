import Subthree.RootedSummability

/-! Almost sure convergence with an integrable bound from summable mean increments. -/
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
variable {P Q L : Level W} {t : Q.Label → P.Label} {a b c d M N ε : ℝ}
variable {H F G : Table W}
open MeasureTheory
open scoped ENNReal
variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z}
  {F₁ F₂ : ℕ → Z → ℝ} {p : ℕ → Level W}

def pointLimit (f : ℕ → Z → ℝ) (z : Z) := liminf (fun n => f n z) atTop

structure Dominated (ρ : Measure Z) (f : ℕ → Z → ℝ) : Prop where
  meas : ∀ n, Measurable (f n)
  majorant : ∃ B, Integrable B ρ ∧ ∀ᵐ z ∂ρ, ∀ n, ‖f n z‖ ≤ B z
  limit : ∀ᵐ z ∂ρ, Tendsto (fun n => f n z) atTop (𝓝 (pointLimit f z))

lemma step_bound {f : ℕ → ℝ} (hs : Summable (fun n => |f n - f (n+1)|)) (n : ℕ) :
    ‖f n‖ ≤ |f 0| + ∑' k, |f k - f (k+1)| := by
  have ht := dist_le_range_sum_dist f n
  simp only [Real.dist_eq] at ht
  have hr := ht.trans (hs.sum_le_tsum _ (fun _ _ => abs_nonneg _))
  rw [Real.norm_eq_abs]
  rw [add_comm,← sub_le_iff_le_add]
  exact (abs_sub_abs_le_abs_sub (f n) (f 0)).trans ((abs_sub_comm _ _).le.trans hr)

lemma dominated_of_steps (hm : ∀ n, Measurable (F₁ n)) (hi : ∀ n, Integrable (F₁ n) ρ)
    (hs : Summable fun n => ∫ z, |F₁ n z - F₁ (n+1) z| ∂ρ) :
    Dominated ρ F₁ := by
  obtain ⟨he,hb⟩ := sum_majorant (F₁ := fun n z => F₁ n z - F₁ (n+1) z)
    (fun n => (hm n).sub (hm _)) (fun n => (hi n).sub (hi _)) hs
  refine ⟨hm,⟨_,(hi 0).abs.add hb,?_⟩,?_⟩
  · filter_upwards [he] with z hz
    exact step_bound (f := fun n => F₁ n z) hz
  filter_upwards [he] with z hz
  have hc : CauchySeq (fun n => F₁ n z) := cauchySeq_of_summable_dist (by
    simpa only [Real.dist_eq] using! hz)
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  rw [pointLimit,hv.liminf_eq]
  exact hv

end Subthree.Frob.Tensor.Rooted
