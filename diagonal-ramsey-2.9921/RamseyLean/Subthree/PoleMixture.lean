import Subthree.SimpleFactor

/-! Finite convex combinations of normalized simple fractions. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

def combine (t : ℝ) (A B : ℝ → ℂ) (u : ℝ) :=
  (t:ℂ)*A u + ((1-t:ℝ):ℂ)*B u

inductive Mix (a b : ℝ) : (ℝ → ℂ) → Prop
  | single {σ : ℝ} (hs : σ ∈ Icc a b) : Mix a b (simple σ)
  | join {A B : ℝ → ℂ} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
      (h : Mix a b A) (k : Mix a b B) : Mix a b (combine t A B)

namespace Mix
variable {a b c d : ℝ} {A B : ℝ → ℂ}

lemma mono (h : Mix a b A) (hac : c ≤ a) (hbd : b ≤ d) : Mix c d A := by
  induction h with
  | single he => exact single (Icc_subset_Icc hac hbd he)
  | join ht _ _ ih ik => exact join ht ih ik

lemma one (ha : a ≤ 0) (hb : 0 ≤ b) : Mix a b (fun _ => 1) := by
  simpa only [show simple 0 = (fun _ => 1) from funext simple_zero] using
    (single (a := a) (b := b) (σ := 0) ⟨ha,hb⟩)

lemma bound (h : Mix a b A) (u : ℝ) : ‖A u‖ ≤ 1 := by
  induction h with
  | single => exact simple_bound _ _
  | @join A B t ht _ _ ih ik =>
    unfold combine
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ht.1,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith only [mul_le_of_le_one_right ht.1 ih,mul_le_of_le_one_right (sub_nonneg.mpr ht.2) ik]

lemma expansion (h : Mix a b A) (ha : -2 < a) (hb : b < 2) {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) :
    Expansion (fun u => raw s u * A u) := by
  induction h with
  | single he =>
    exact simple_expansion hs (abs_lt.mpr ⟨ha.trans_le he.1,he.2.trans_lt hb⟩)
  | @join A B t ht _ _ ih ik =>
    have he : (fun u => raw s u * combine t A B u) =
        (fun u => (t:ℂ)*(raw s u*A u) + ((1-t:ℝ):ℂ)*(raw s u*B u)) := by
      funext u
      unfold combine
      ring
    rw [he]
    exact (ih.mul ht.1).add (ik.mul (sub_nonneg.mpr ht.2))

theorem good (h : Mix a b A) (ha : -2 < a) (hb : b < 2) {s D : ℝ}
    (hs : s ∈ Ico (0:ℝ) 1) (hd : 0 < D) :
    Good (fun u => baseFn s D u * A u) := by
  simp only [raw_damped,mul_assoc]
  exact (h.expansion ha hb hs).good hd

end Mix

end Inverse

end Subthree.Marginal.Extreme
