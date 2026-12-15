import Subthree.SelectEvent

/-! On a positive event preserve one bounded average and one vanishing average along the same sequence of points. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Cells
variable {W I J : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b c M : ℝ}

variable {E : Event W} {f g e q : ∀ i, W i → ℝ}

theorem select_two (hp : 0 < prob μ E) (hq : ∀ i w, 0 ≤ q i w)
    (he : ∀ i w, 0 ≤ e i w) (hb : Bounded fun i => (μ i).mean (q i))
    (ht : Tendsto (fun i => (μ i).mean (e i)) U (𝓝 0)) :
    ∃ w : ∀ i, W i, (∀ᶠ i in U, w i ∈ E i) ∧ Bounded (fun i => q i (w i)) ∧
      Tendsto (fun i => e i (w i)) U (𝓝 0) := by
  let a := fun i => (μ i).mean (e i) + Ultra.allowance i
  have ha (i) : 0 < a i := add_pos_of_nonneg_of_pos ((μ i).mean_nonneg (he i)) (Ultra.allowance_pos _)
  have hl : Tendsto a U (𝓝 0) := by
    simpa only [add_zero] using ht.add (Ultra.allowance_limit.mono_left Nat.hyperfilter_le_atTop)
  let v := fun i w => e i w * (a i)⁻¹
  have hn (i w) : 0 ≤ v i w := mul_nonneg (he i w) (inv_pos.mpr (ha i)).le
  have hv : Bounded fun i => (μ i).mean (v i) := by
    refine ⟨1,.of_forall fun i => ?_⟩
    rw [abs_of_nonneg ((μ i).mean_nonneg (hn i))]
    unfold v
    rw [Weights.mean_right,← div_eq_mul_inv,div_le_one (ha i)]
    exact le_add_of_nonneg_right (Ultra.allowance_pos i).le
  have hu : Bounded fun i => (μ i).mean fun w => q i w + v i w := by
    simp only [Weights.mean_add]
    exact hb.add hv
  obtain ⟨w,hw,hd⟩ := select_cost hp (fun i w => add_nonneg (hq i w) (hn i w)) hu
  refine ⟨w,hw,hd.mono (.of_forall fun i => ?_),?_⟩
  · rw [abs_of_nonneg (hq _ _)]
    exact le_add_of_nonneg_right (hn _ _)
  have hc : Bounded fun i => v i (w i) := hd.mono (.of_forall fun i => by
    rw [abs_of_nonneg (hn _ _)]
    exact le_add_of_nonneg_left (hq _ _))
  have hh := hc.converges.mul hl
  rw [mul_zero] at hh
  exact hh.congr fun i => by unfold v; rw [mul_assoc,inv_mul_cancel₀ (ha i).ne',mul_one]


end Cells

end Subthree.Frob
