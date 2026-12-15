import Subthree.FiniteEntropy

/-! A finite total variation estimate via square roots of masses.
The factor four suffices for the deterministic observation argument. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Ent
open scoped Topology

namespace Observe
variable {W L B : Type} [Fintype W] [DecidableEq W] [Fintype L] [Fintype B]
  {μ : Weights W} {z w : W → W} {f g : W → ℝ}

lemma scalar_root {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 < p → 0 < q) :
    (√p - √q)^2 ≤ p * (log p - log q) + q - p := by
  rcases hp.eq_or_lt with he|he
  · simp [← he,Real.sq_sqrt hq]
  have hu := Bounds.cross_term (Real.sqrt_nonneg p) (Real.sqrt_pos.mpr (ha he))
  rw [Real.log_sqrt (he.le),Real.log_sqrt hq] at hu
  have hh := mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg p)
  rw [mul_sub,← mul_assoc,Real.mul_self_sqrt hp,← mul_assoc,Real.mul_self_sqrt hp,
    mul_sub,Real.mul_self_sqrt hp] at hh
  rw [sub_sq,Real.sq_sqrt hp,Real.sq_sqrt hq]
  linarith only [hh]

def distance (p q : Weights L) := ∑ l, |p.mass l - q.mass l|

lemma distance_nn (p q : Weights L) : 0 ≤ distance p q :=
  sum_nonneg fun _ _ => abs_nonneg _

lemma root_bound {p q : Weights L} (ha : AC p q) :
    ∑ l, (√(p.mass l) - √(q.mass l))^2 ≤ KL p q := by
  have hh := sum_le_sum (s := univ) fun l _ => scalar_root (p.nonneg l) (q.nonneg l) (ha l)
  rw [sum_sub_distrib,sum_add_distrib,p.total,q.total,add_sub_cancel_right] at hh
  exact hh

theorem distance_sq {p q : Weights L} (ha : AC p q) : (distance p q)^2 ≤ 4*KL p q := by
  let f l := (√(p.mass l) - √(q.mass l))^2
  let g l := 2 * (p.mass l + q.mass l)
  have hg (l) : 0 ≤ g l := mul_nonneg (by norm_num) (add_nonneg (p.nonneg _) (q.nonneg _))
  have hs : ∑ l, g l = 4 := by
    simp only [g,← mul_sum,sum_add_distrib,p.total,q.total]
    norm_num
  have he (l) : |p.mass l - q.mass l|^2 ≤ g l * f l := by
    have h₁ := sq_nonneg (√(p.mass l) - √(q.mass l))
    have h₂ : (√(p.mass l) + √(q.mass l))^2 ≤ g l := by
      unfold g
      rw [sub_sq,Real.sq_sqrt (p.nonneg _),Real.sq_sqrt (q.nonneg _)] at h₁
      rw [add_sq,Real.sq_sqrt (p.nonneg _),Real.sq_sqrt (q.nonneg _)]
      linarith only [h₁]
    rw [sq_abs,show p.mass l - q.mass l =
        (√(p.mass l) + √(q.mass l))*(√(p.mass l) - √(q.mass l)) by
          rw [← sq_sub_sq,Real.sq_sqrt (p.nonneg _),Real.sq_sqrt (q.nonneg _)],mul_pow]
    exact mul_le_mul_of_nonneg_right h₂ h₁
  have hh := sum_sq_le_sum_mul_sum_of_sq_le_mul (s := univ)
    (fun l _ => hg l) (fun l _ => show 0 ≤ f l from sq_nonneg _) (fun l _ => he l)
  rw [hs] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (root_bound ha) (by norm_num))

theorem distance_drop (μ : Weights W) (p : W → Weights L) (hw : Refines w z) :
    (μ.mean (fun i => distance (predict μ w p i) (predict μ z p i)))^2 ≤
      4*(risk μ p z - risk μ p w) := by
  have hh := Variation.cs μ (fun i => distance (predict μ w p i) (predict μ z p i)) (fun _ => 1)
  simp only [mul_one,one_pow,Weights.mean_const] at hh
  apply hh.trans
  rw [← drop μ p hw,← Weights.mean_scale]
  exact μ.mean_except fun _ hi => distance_sq (predict_ac hw p hi)

end Observe
end Subthree
