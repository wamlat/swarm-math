import Subthree.CellFactorial

/-! Under square-root growth of Gram norms every unit primitive two-slot direction has bounded conditional second moment. -/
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

variable {E : Event W} (h : HasMoments μ x)

def Fast (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i)) (M : ℝ) :=
  ∀ᶠ s : ℕ in atTop, limit (fun i => gramMoment (μ i) (x i) (2*s)) ≤ (M * (s:ℝ))^s

lemma fourth_index (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i)) (s : ℕ) (i : ℕ) :
    gramMoment (μ i) (rowPower Bool x i) (2*s) = gramMoment (μ i) (x i) (2*(2*s)) := by
  simp only [gramMoment,Weights.avg,kernel,rowPower,tensors,same,word_inner,prod_const,card_univ,
    Fintype.card_bool,← pow_mul]

include h in
theorem primitive_bound (hp : 0 < prob μ E) (hM : 0 ≤ M) (hg : Fast μ x M)
    (z : Seq (Slots Bool I)) (hz : Primitive (Ultra.image z)) (hu : ‖Ultra.image z‖ = 1) :
    second (condition μ E) (rowPower Bool x) z ^ 2 ≤ exp 1 * (8*M^2) := by
  apply factorial_cap hM hp
  have hs : Tendsto (fun s : ℕ => 2*s) atTop atTop :=
    tendsto_atTop_mono (fun s => by change s ≤ 2*s; omega) tendsto_id
  filter_upwards [hs.eventually hg] with s hsg
  have hv := hz.slot hu ((condition_moments h hp).rows Bool) s
  rw [Fintype.card_bool,show 2-1 = (1:ℕ) from rfl,pow_one] at hv
  apply (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans
  apply (condition_compare (h.rows Bool) hp s).trans
  simp_rw [fourth_index μ x]
  exact hsg


end Cells

end Subthree.Frob
