import Subthree.CellEstimate

/-! A fourth Gram moment controls normalized cell moments even when a label has vanishing mass. -/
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

lemma pair_cut (μ : ∀ i, Weights (W i)) (E : Event W) (i : ℕ)
    (g : W i → W i → ℝ) (hg : ∀ v w, 0 ≤ g v w) :
    ((μ i).mean (mark E i))^2 * (condition μ E i).avg g ≤ (μ i).avg g := by
  rw [pow_two,mul_assoc,Weights.avg_rows,Weights.avg_rows,
    ← (condition_density μ E i).test,← Weights.mean_scale]
  apply (μ i).mean_mono
  intro v
  rw [mul_left_comm,← (condition_density μ E i).test]
  apply (mul_le_of_le_one_left ((μ i).mean_nonneg fun w =>
    mul_nonneg (mark_nn _ _ _) (hg v w)) (mark_le _ _ _)).trans
  exact (μ i).mean_mono fun w => mul_le_of_le_one_left (hg v w) (mark_le _ _ _)

lemma pair_power {Y : Type} [Fintype Y] (ν : Weights Y) (g : Y → Y → ℝ)
    (hg : ∀ v w, 0 ≤ g v w) (k : ℕ) :
    ν.avg g ^ k ≤ ν.avg (fun v w => g v w ^ k) := by
  rw [Weights.avg_rows,Weights.avg_rows]
  apply (Observe.mean_power ν (fun v => ν.mean_nonneg (hg v)) k).trans
  exact ν.mean_mono fun v => Observe.mean_power ν (hg v) k

theorem rare_fourth (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i)) (E : Event W)
    (i : ℕ) {f : W i → ℝ} (hf : ∀ w, |f w| ≤ 1) :
    ((μ i).mean (mark E i) * ‖moment (condition μ E i) (x i) f‖^2)^4 ≤
      ((μ i).mean (mark E i))^2 * gramMoment (μ i) (x i) 4 := by
  have he := moment_bound (condition μ E i) (x i) f hf
  rw [one_pow,one_mul] at he
  have hq := (pow_le_pow_left₀ (sq_nonneg _) he 4).trans
    (pair_power _ _ (fun _ _ => abs_nonneg _) _)
  simp only [Even.pow_abs (by decide : Even 4)] at hq
  rw [mul_pow,show (4:ℕ) = 2+2 from rfl,pow_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left hq (sq_nonneg _)).trans
  exact pair_cut μ E i _ (fun _ _ => by positivity)


end Cells

end Subthree.Frob
