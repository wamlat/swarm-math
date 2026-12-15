import Subthree.PoleMixture

/-! Include the endpoints by a dominated limit. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

variable {a b : ℝ} {A : ℝ → ℂ}

lemma Mix.scale (h : Mix a b A) {r : ℝ} (hr : 0 ≤ r) :
    Mix (r*a) (r*b) (fun u => A (r*u)) := by
  induction h with
  | @single σ hs =>
    have he : (fun u => simple σ (r*u)) = simple (r*σ) := by
      funext u
      unfold simple linear
      rw [mul_left_comm σ r,mul_assoc]
    rw [he]
    exact single ⟨mul_le_mul_of_nonneg_left hs.1 hr,mul_le_mul_of_nonneg_left hs.2 hr⟩
  | join ht _ _ ih ik => exact join ht ih ik

lemma Mix.cont (h : Mix a b A) : Continuous A := by
  induction h with
  | @single σ _ =>
    exact Continuous.div continuous_const (by unfold linear; fun_prop) (linear_ne σ)
  | join _ _ _ ih ik => exact (continuous_const.mul ih).add (continuous_const.mul ik)

variable {s D : ℝ}

lemma base_int (hs : s ∈ Ico (0:ℝ) 1) (hd : 0 < D) : Integrable (baseFn s D) := by
  have h := (Mix.one (le_refl (0:ℝ)) le_rfl).good (by norm_num) (by norm_num) hs hd
  simpa only [mul_one] using h.int

lemma good_base_limit {G : ℕ → ℝ → ℂ} (hs : s ∈ Ico (0:ℝ) 1) (hd : 0 < D)
    (hg : ∀ n, Good (fun u => baseFn s D u * G n u)) (hb : ∀ n u, ‖G n u‖ ≤ 1)
    (ht : ∀ u, Tendsto (fun n => G n u) atTop (𝓝 (A u))) :
    Good (fun u => baseFn s D u * A u) :=
  good_limit hg (base_int hs hd).norm (fun n u => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb n u))
    (fun u => (ht u).const_mul _)

theorem Mix.closed (h : Mix (-2) 2 A) (hs : s ∈ Ico (0:ℝ) 1) (hd : 0 < D) :
    Good (fun u => baseFn s D u * A u) := by
  let r (n : ℕ) := 1-Kernel.damping n
  have ht : Tendsto r atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub Kernel.vanishes
  apply good_base_limit (G := fun n u => A (r n*u)) hs hd _ (fun _ _ => h.bound _) _
  · intro n
    have hp : 0 ≤ r n := sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) |>.trans (by norm_num))
    have hn : r n < 1 := sub_lt_self _ (Kernel.damping_pos n)
    exact (h.scale hp).good (by linarith) (by linarith) hs hd
  intro u
  exact h.cont.continuousAt.tendsto.comp (by simpa using ht.mul_const u)


end Inverse

end Subthree.Marginal.Extreme
