import Subthree.LikelihoodSamplePerturb

/-! Each fixed measurement is stable under spectral clipping in mean absolute error. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
variable {ε δ b c M r : ℝ} {p₁ p₂ e e' h : ScalarTest}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {v : Vec J} {T : Matrix I I ℝ}
  {φ : ℝ → ℝ}
open Quad (vectorize flatten)
open Ent.Normal (pair_inner)
variable {P : Matrix I I ℝ} {S : Vec (I × I)}
open Ent.Normal (positive_pair axes_pair axes_positive)
variable {d : ℝ} (X : Sample)
open Ent (HasMean)
variable {k : ℕ}
variable {l : Filter Sample} {Y : Matrix I I ℝ}

lemma ClampLimit.power_limit (h : ClampLimit l L) (n : ℕ) :
    Tendsto (fun X => ‖X.matrix^(n+1)-X.capped.matrix^(n+1)‖) l (𝓝 0) := by
  have ht := h.distance.const_mul (((n:ℝ)+1)*L^n)
  rw [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [h.size] with X hx
  exact power_perturb hx.2 (X.capped_size.trans hx.2) _

lemma Stable.observation (h : ClampLimit l L) (n : ℕ) :
    Stable l (fun _ _ u => u n) := by
  refine ⟨Poly.obs n,?_⟩
  intro ε he
  cases n with
  | zero =>
    refine Eventually.of_forall fun X => ?_
    have heq : X.change (fun _ _ u => u 0) = fun _ => 0 := by
      funext w
      simp only [Sample.change,Sample.eval,standardTest,reading,Sample.capped,sub_self,abs_zero]
    rw [heq]
    exact Upper.of_mean (HasMean.const _ _) he.le
  | succ n =>
    let M := momentLimit 1 1 1
    let δ := ε/(|M|+1)
    have hd : 0 < δ := by unfold δ; positivity
    have hb : δ*M ≤ ε := by
      apply (mul_le_mul_of_nonneg_left ((le_abs_self M).trans
        (le_add_of_nonneg_right zero_le_one)) hd.le).trans_eq
      exact div_mul_cancel₀ _ (by positivity)
    filter_upwards [(h.power_limit n).eventually (gt_mem_nhds hd)] with X hx
    exact (reading_distance X.v X.symm X.capped.symm n hd
      (le_of_lt hx)).weaken hb

end Chaos

end Subthree.Frob.Residual.Retain
