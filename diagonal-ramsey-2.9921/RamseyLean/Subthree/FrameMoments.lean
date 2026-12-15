import Subthree.StandardFrame

/-! Derive the score identity from the Laplace transform. -/
noncomputable section
namespace Subthree.Regular
open MeasureTheory Real Set Filter
open scoped Topology

open ProbabilityTheory Finset

namespace Frame
variable {n : ℕ} (G : Frame n)

lemma var_Z : Var[G.Z; G.μ] = 1 := by
  rw [variance_eq_integral G.measZ.aemeasurable,G.mean_Z]
  simpa using G.second_Z

lemma var_U (i : Fin n) : Var[G.U i; G.μ] = 2 := by
  rw [variance_eq_integral (G.meas_U i).aemeasurable,G.mean_U]
  simpa using G.second_U i

def component (v : ℝ) (a : Fin n → ℝ) : Option (Fin n) → G.Ω → ℝ
  | none => fun w => v * G.Z w
  | some i => fun w => a i * G.U i w

variable (v : ℝ) (a : Fin n → ℝ)

lemma component_lp (i : Option (Fin n)) : MemLp (G.component v a i) 2 G.μ := by
  cases i with
  | none => exact G.lp_Z.const_mul _
  | some i => exact (G.lp_U i).const_mul _

lemma component_mean (i : Option (Fin n)) :
    (∫ w, G.component v a i w ∂G.μ) = 0 := by
  cases i <;> simp [component,integral_const_mul,G.mean_Z,G.mean_U]

lemma component_independent : iIndepFun (G.component v a) G.μ := by
  let f : Option (Fin n) → ℝ → ℝ
    | none => fun x => v*x
    | some i => fun x => a i * (1-x^2)
  have he : G.component v a = fun i => f i ∘ G.all i := by
    funext i
    cases i <;> rfl
  rw [he]
  exact G.joint.independent.comp _ (by rintro (_|i) <;> dsimp only [f] <;> fun_prop)

theorem component_var :
    Var[(∑ i, G.component v a i); G.μ] = v^2 + 2 * ∑ i, (a i)^2 := by
  rw [IndepFun.variance_sum (fun i _ => G.component_lp v a i)
    (fun i _ j _ hij => (G.component_independent v a).indepFun hij),Fintype.sum_option]
  simp only [component,variance_const_mul,G.var_Z,G.var_U,mul_one,← Finset.sum_mul]
  ring

theorem moments : G.Moments := by
  intro c v a
  let Y := ∑ i, G.component v a i
  have hy : MemLp Y 2 G.μ := memLp_finsetSum' univ (fun i _ => G.component_lp v a i)
  have hm : (∫ w, Y w ∂G.μ) = 0 := by
    simp only [Y,Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (G.component_lp v a i).integrable (by norm_num))]
    simp only [G.component_mean,Finset.sum_const_zero]
  have he : G.score c v a = fun w => c + Y w := by
    ext
    dsimp only [Y]
    rw [Finset.sum_apply]
    simp only [score,Fintype.sum_option,component,U,add_assoc]
  have hp : MemLp (G.score c v a) 2 G.μ := by
    rw [he]
    exact (memLp_const c).add hy
  have hz : (∫ w, G.score c v a w ∂G.μ) = c := by
    rw [he,integral_add (integrable_const _) (hy.integrable (by norm_num)),hm]
    simp
  have hv : Var[G.score c v a; G.μ] = v^2 + 2 * ∑ i, (a i)^2 := by
    rw [he,variance_const_add hy.aestronglyMeasurable]
    exact G.component_var v a
  rw [variance_eq_sub hp,hz] at hv
  simp only [Pi.pow_apply] at hv
  exact ⟨(memLp_two_iff_integrable_sq hp.aestronglyMeasurable).mp hp,by linarith⟩

end Frame
end Subthree.Regular
