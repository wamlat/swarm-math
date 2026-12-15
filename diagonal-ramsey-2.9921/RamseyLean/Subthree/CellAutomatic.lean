import Subthree.CellPrimitiveBound

/-! Automatic uniformity of the covariance bound for diffuse observations of square-root moment growth. -/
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

lemma primitive_average (hd : Diffuse μ x) (E : Event W) :
    Primitive (average (h.rows Bool) E) :=
  (hd.pair h Fintype.card_bool (indicator E)).smul _

theorem automatic (hd : Diffuse μ x) (hM : 0 ≤ M) (hg : Fast μ x M) :
    Uniform (h.rows Bool) (√(√(exp 1 * (8*M^2)))) := by
  intro E
  let v := average (h.rows Bool) E
  rcases (prob_nn μ E).eq_or_lt with he|he
  · rw [average,← he,_root_.inv_zero,zero_smul,norm_zero]
    exact sqrt_nonneg _
  rcases (norm_nonneg v).eq_or_lt with hn|hn
  · exact hn.ge.trans (sqrt_nonneg _)
  obtain ⟨z,hz⟩ := representative (‖v‖⁻¹ • v)
  have hp : Primitive (Ultra.image z) := by
    rw [hz]
    exact (primitive_average h hd E).smul _
  have hu : ‖Ultra.image z‖ = 1 := by
    rw [hz,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  have hb := primitive_bound h he hM hg z hp hu
  have hj := condition_jensen (h.rows Bool) he z
  have ht : ⟪Ultra.image z,v⟫ = ‖v‖ := by
    rw [hz,real_inner_smul_left,real_inner_self_eq_norm_sq,pow_two,inv_mul_cancel_left₀ hn.ne']
  rw [show average (h.rows Bool) E = v from rfl,ht] at hj
  exact Real.le_sqrt_of_sq_le (hj.trans (Real.le_sqrt_of_sq_le hb))

theorem growth_uniform (hd : Diffuse μ x) (hg : Growth μ x 1) :
    ∃ M : ℝ, 0 ≤ M ∧ Uniform (h.rows Bool) M := by
  obtain ⟨M,hM,hg⟩ := hg
  simp only [Real.rpow_one] at hg
  exact ⟨_,sqrt_nonneg _,automatic h hd hM hg⟩


end Cells

end Subthree.Frob
