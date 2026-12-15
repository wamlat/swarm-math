import Subthree.LossRows

/-! Two complementary restrictions of the original list dominate any signed row factor in a single pairing. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a b : I → Finset V} {r B δ C D : ℝ} {n k m : ℕ}
variable {u v : W → I → ℝ} {K H : I → W → W → ℝ} {d : ℝ}

def takeRow (f : W → I → ℝ) (p : W → I → Prop) (w : W) (l : I) :=
  if p w l then f w l else 0

omit [Fintype W] [Fintype I] in
lemma takeRow_le (hf : ∀ i l, 0 ≤ f i l) (p : W → I → Prop) (i : W) (l : I) :
    0 ≤ takeRow f p i l ∧ takeRow f p i l ≤ f i l := by
  unfold takeRow
  split <;> simp [hf]

omit [Fintype W] [Fintype I] in
lemma Bits.takeRow (hf : Bits f) (p : W → I → Prop) : Bits (Labels.takeRow f p) := by
  intro w l
  unfold Labels.takeRow
  split
  · exact hf w l
  exact Or.inl rfl

lemma hits_corner (μ : Weights W) (v : W → I → ℝ) (K : I → W → W → ℝ)
    (hu : ∀ i l, |u i l| ≤ f i l) :
    ∃ p q : W → I → Prop, |onHits μ u v K| ≤
      onHits μ (takeRow f p) v K - onHits μ (takeRow f q) v K := by
  let p := fun i l => 0 ≤ rowForm μ v K i l
  refine ⟨p,fun i l => ¬p i l,?_⟩
  rw [hits_rows,hits_rows,hits_rows,← Weights.mean_sub]
  apply (Residual.Pivot.mean_abs _ _).trans
  apply Weights.mean_mono
  intro i
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro l _
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right (hu i l) (abs_nonneg _)).trans_eq
  by_cases he : p i l
  · rw [abs_of_nonneg he,takeRow,takeRow,ite_eq_left he,ite_eq_right (not_not.mpr he),
      zero_mul,sub_zero]
  rw [abs_of_neg (lt_of_not_ge he),takeRow,takeRow,ite_eq_left he,ite_eq_right he,
    zero_mul,zero_sub,mul_neg]

end Subthree.Labels
