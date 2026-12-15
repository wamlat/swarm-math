import Subthree.PredictedPair

/-! Conditional product laws. Peel off one coordinate at a time,
with the other coordinates as the auxiliary observation. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Ent
open scoped Topology

namespace Observe
variable {W L B : Type} [Fintype W] [DecidableEq W] [Fintype L] [Fintype B]
  {μ : Weights W} {z w : W → W} {f g : W → ℝ}

variable {p : W → Weights L} {τ : ℝ} {r : W → W}

def cons {d : ℕ} (l : L) (b : Fin d → L) :=
  Fin.cons (α := fun _ => L) l b

lemma sum_tuples {d : ℕ} (F : (Fin (d+1) → L) → ℝ) :
    ∑ v, F v = ∑ b : Fin d → L, ∑ l, F (cons l b) := by
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => L)).sum_comp F,Fintype.sum_prod_type,sum_comm]
  rfl

omit [Fintype L] in
lemma prod_cons {d : ℕ} (f : L → ℝ) (b : Fin d → L) (l : L) :
    ∏ j, f (cons l b j) = (∏ j, f (b j))*f l := by
  rw [Fin.prod_univ_succ,mul_comm]
  simp only [cons,Fin.cons_zero,Fin.cons_succ]

def draws (d : ℕ) (p : Weights L) : Weights (Fin d → L) where
  mass b := ∏ j, p.mass (b j)
  nonneg _ := prod_nonneg fun _ _ => p.nonneg _
  total := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [sum_tuples]
      simp only [prod_cons,← mul_sum,p.total,mul_one]
      exact ih

lemma draws_cons (p : Weights L) {d : ℕ} (b : Fin d → L) (l : L) :
    (draws (d+1) p).mass (cons l b) = (draws d p).mass b * p.mass l :=
  prod_cons p.mass b l

def errorAt (μ : Weights W) (z : W → W) (p : W → Weights L) (d : ℕ) (i : W) :=
  distance (predict μ z (fun v => draws d (p v)) i) (draws d (predict μ z p i))

lemma entry_error (μ : Weights W) (z : W → W) (p : W → Weights L)
    (d : ℕ) (i : W) (b : Fin d → L) (l : L) :
    let g := fun v => draws d (p v)
    let q := predict μ z p i
    |(predict μ z (fun v => draws (d+1) (p v)) i).mass (cons l b) -
      (draws (d+1) q).mass (cons l b)| ≤
      |diff μ z p g i b l| + |(predict μ z g i).mass b - (draws d q).mass b| * q.mass l := by
  intro g q
  have he : (predict μ z (fun v => draws (d+1) (p v)) i).mass (cons l b) =
      project μ z (fun v => (g v).mass b * (p v).mass l) i := by
    simp only [prediction,draws_cons,g]
  rw [he,draws_cons]
  have hv := abs_sub_le (project μ z (fun v => (g v).mass b*(p v).mass l) i)
    ((predict μ z g i).mass b * q.mass l) ((draws d q).mass b * q.mass l)
  rw [← sub_mul,abs_mul,abs_of_nonneg (q.nonneg l)] at hv
  exact hv

lemma next_error (μ : Weights W) (z : W → W) (p : W → Weights L) (d : ℕ) (i : W) :
    errorAt μ z p (d+1) i ≤
      (∑ b, ∑ l, |diff μ z p (fun v => draws d (p v)) i b l|) + errorAt μ z p d i := by
  unfold errorAt distance
  rw [sum_tuples]
  apply (sum_le_sum fun b _ => sum_le_sum fun l _ => entry_error μ z p d i b l).trans
  simp only [sum_add_distrib,← mul_sum,Weights.total,mul_one,le_refl]

def radius (τ H : ℝ) (d : ℕ) := √(4*(τ*((d:ℝ)*H)))

theorem Optimal.step (ho : Optimal μ p τ r z) (d : ℕ) :
    μ.mean (errorAt μ z p (d+1)) ≤
      radius τ (log (Fintype.card L)) d + μ.mean (errorAt μ z p d) := by
  apply (μ.mean_mono (next_error μ z p d)).trans
  rw [Weights.mean_add]
  have h := ho.pair (fun i => draws d (p i))
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log_pow] at h
  exact add_le_add_left h _

theorem Optimal.tuples (ho : Optimal μ p τ r z) (d : ℕ) :
    μ.mean (errorAt μ z p d) ≤ (d:ℝ)*radius τ (log (Fintype.card L)) d := by
  induction d with
  | zero =>
    apply μ.mean_le
    intro i
    simp [errorAt,distance,prediction,draws,project,Weights.mean_const]
  | succ d ih =>
    have hl : 0 ≤ log (Fintype.card L) := (risk_nn μ p z).trans (risk_le μ p z)
    have he : radius τ (log (Fintype.card L)) d ≤ radius τ (log (Fintype.card L)) (d+1) := by
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_succ d)) hl) ho.pos.le) (by norm_num)
    apply (ho.step d).trans
    rw [Nat.cast_succ]
    linarith only [ih,he,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) d)]

end Observe
end Subthree
