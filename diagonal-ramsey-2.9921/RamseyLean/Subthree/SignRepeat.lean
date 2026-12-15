import Subthree.SignPair

/-! Replace each coordinate by m copies scaled by the inverse square
root of m. This preserves the squared length and makes each bias small. -/
noncomputable section
namespace Subthree.Signs
open Overlaps Real Finset Ent Coins Filter
open scoped Topology
variable {I W V : Type} [Fintype I] [DecidableEq I] [Fintype W] [Fintype V]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b c : ℝ}
  {a v : I → ℝ} {m : ℕ}

def copies (m : ℕ) (a : I → ℝ) (j : I × Fin m) := a j.1 / √(m:ℝ)

omit [DecidableEq I] in
lemma copies_length (hm : 0 < m) (a : I → ℝ) :
    lengthSq (copies m a) = lengthSq a := by
  rw [lengthSq,Fintype.sum_prod_type]
  simp only [copies,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,
    Real.sq_sqrt (Nat.cast_nonneg _),mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),lengthSq]

omit [DecidableEq I] in
lemma copies_small (a : W → I → ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ i j, |copies m (a i) j| ≤ 1 := by
  have hh : ∀ᶠ m : ℕ in atTop, ∀ i j, (a i j)^2 ≤ (m:ℝ) :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  filter_upwards [hh,eventually_gt_atTop 0] with m h hm
  intro i j
  rw [copies,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),div_le_iff₀ (by positivity),one_mul]
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact h _ _)

lemma repeated_tilt (a : W → I → ℝ) :
    ∀ᶠ m : ℕ in atTop, RowTilt (law fair (I × Fin m)) (fun i => tilt (copies m (a i)))
      (fun i => lengthSq (a i)) := by
  filter_upwards [copies_small a,eventually_gt_atTop 0] with m h hm
  refine ⟨fun i => tilt_nn (h i),fun _ => tilt_mean _,fun _ => length_nn _,fun i => ?_⟩
  exact (tilt_square (copies m (a i))).trans_eq (congrArg Real.exp (copies_length hm _))

omit [DecidableEq I] in
lemma repeated_wave (hm : 0 < m) (hv : lengthSq v ≤ 1) (z : I × Fin m → Bool) :
    0 ≤ wave (copies m v) z ∧ wave (copies m v) z ≤ 2 :=
  wave_box ((copies_length hm _).trans_le hv) z

end Subthree.Signs
