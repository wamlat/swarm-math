import Subthree.LikelihoodRampChoice

/-! Realize a selector competitive in a prescribed price direction with a shift bounded independently of the dimension. -/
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
variable {p' : ℕ} {a : ℝ}

lemma Sample.shift_score (t c : ℝ) (p : ℕ) (w : X.Ω) :
    X.eval (priceTest t p c) w = c + X.eval (priceTest t p 0) w := by
  simp only [Sample.eval,standardTest,priceTest,zero_add,add_assoc]

theorem selector_direction (hd : 0 < d) (hu : d ≤ 1) (hL : 0 ≤ L) (t : ℝ) (p : ℕ)
    (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : Sample, ‖X.v‖ ≤ L → ‖X.matrix‖ ≤ L →
    ∃ c ∈ Set.Icc (-C) C, ∃ D : Pick X d,
      X.expect (fun s τ u => max 0 (priceTest t p c s τ u)) ≤
        (∫ w, D.H w * X.eval (priceTest t p c) w ∂X.law) + ε := by
  have hf := priceTest_poly t p 0
  obtain ⟨M,_,_,hm⟩ := hf.square_budget hL
  obtain ⟨C,hC,hb,hy⟩ := ramp_choice hd hu (half_pos he) M
  refine ⟨C,hC,?_⟩
  intro X hv hx
  have ht : Upper X.law (fun w => (X.eval (priceTest t p 0) w)^2) M := hm _ _ hv hx X.symm
  obtain ⟨c,hc,H,h₁,h₂,h₃,h₄⟩ := hy X.law _ (hf.eval_measurable X) ht
  let D : Pick X d := ⟨H,h₁,h₂,h₃⟩
  refine ⟨c,hc,D,?_⟩
  have ha := (priceTest_poly t p c).eval_integrable X
  have hi := D.mul_finite ha
  have hj : Upper X.law (fun _ => ε/2) (ε/2) :=
    Upper.of_mean (HasMean.const _ _) le_rfl
  have hk := hj.add (ht.scale (inv_pos.mpr hC).le)
  have hl : Integrable (fun w => max 0 (X.eval (priceTest t p c) w)) X.law :=
    (integrable_zero _ ℝ _).sup ha
  apply (integral_mono hl (hi.add hk.1) ?_).trans
  · simp only [Pi.add_apply,integral_add hi hk.1]
    apply add_le_add le_rfl
    exact hk.2.trans (by linarith only [hb])
  intro w
  simp only [Pi.add_apply,X.shift_score t c p]
  exact h₄ w

end Chaos

end Subthree.Frob.Residual.Retain
