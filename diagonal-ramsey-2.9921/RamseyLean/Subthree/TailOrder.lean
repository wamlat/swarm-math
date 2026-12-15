import Subthree.StepOrder

/-! The density off the origin is nonnegative on the right. On
the left, division by exp(y/2) makes it nonincreasing. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

structure Tail (B : ℝ → ℝ) : Prop where
  int : Integrable B
  left : ∀ x y : ℝ, x ≤ y → y < 0 → exp (-y/2)*B y ≤ exp (-x/2)*B x
  right : ∀ x : ℝ, 0 < x → 0 ≤ B x

namespace Tail
variable {B C : ℝ → ℝ}

lemma add (h : Tail B) (k : Tail C) : Tail (fun x => B x + C x) := by
  refine ⟨h.int.add k.int,?_,fun x hx => add_nonneg (h.right x hx) (k.right x hx)⟩
  intro x y hx hy
  simp only [mul_add]
  exact add_le_add (h.left x y hx hy) (k.left x y hx hy)

lemma mul (h : Tail B) {c : ℝ} (hc : 0 ≤ c) : Tail (fun x => c * B x) := by
  refine ⟨h.int.const_mul c,?_,fun x hx => mul_nonneg hc (h.right x hx)⟩
  intro x y hx hy
  simp only [mul_left_comm _ c]
  exact mul_le_mul_of_nonneg_left (h.left x y hx hy) hc

lemma ordered (h : Tail B) {x y : ℝ} (_hx : x < 0) (hb : B x < 0)
    (hy : y < 0) (hc : 0 < B y) : y ≤ x := by
  by_contra! hxy
  exact (mul_neg_of_pos_of_neg (exp_pos _) hb).not_ge
    ((mul_pos (exp_pos _) hc).le.trans (h.left x y hxy.le hy))

theorem threshold (h : Tail B) {b : ℝ} (hb : 0 < b) :
    ∃ k ∈ Icc (0:ℝ) 1, ∀ y : ℝ, 0 ≤ (exp (b*y)-k)*((exp (b*y)-1)*B y) := by
  let S := insert (0:ℝ) ((fun x => exp (b*x)) '' {x | x < 0 ∧ 0 < B x})
  have hn : S.Nonempty := Set.insert_nonempty _ _
  have hu : ∀ u ∈ S, u ≤ 1 := by
    rintro u (rfl|⟨x,hx,rfl⟩)
    · exact zero_le_one
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hb.le hx.1.le)
  have ht : BddAbove S := ⟨1,fun _ h => hu _ h⟩
  refine ⟨sSup S,⟨le_csSup ht (Set.mem_insert _ _),csSup_le hn hu⟩,?_⟩
  intro y
  rcases lt_trichotomy y 0 with hy|rfl|hy
  · have he : exp (b*y) - 1 ≤ 0 :=
      sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hb.le hy.le))
    rcases lt_trichotomy (B y) 0 with hm|hm|hm
    · apply mul_nonneg _ (mul_nonneg_of_nonpos_of_nonpos he hm.le)
      apply sub_nonneg.mpr
      apply csSup_le hn
      rintro v (rfl|⟨x,hx,rfl⟩)
      · exact (exp_pos _).le
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h.ordered hy hm hx.1 hx.2) hb.le)
    · simp [hm]
    exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (le_csSup ht (Set.mem_insert_of_mem _ ⟨y,⟨hy,hm⟩,rfl⟩)))
      (mul_nonpos_of_nonpos_of_nonneg he hm.le)
  · simp
  have he : 1 ≤ exp (b*y) := Real.one_le_exp_iff.mpr (mul_pos hb hy).le
  exact mul_nonneg (sub_nonneg.mpr ((csSup_le hn hu).trans he))
    (mul_nonneg (sub_nonneg.mpr he) (h.right _ hy))

end Tail

end Inverse

end Subthree.Marginal.Extreme
