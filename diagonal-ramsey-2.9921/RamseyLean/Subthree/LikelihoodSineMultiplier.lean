import Subthree.LikelihoodSquareApprox

/-! Each sufficiently slow sine is a bounded multiplier. Composing with inverse sine recovers the reading on any chosen interval. -/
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

lemma square_sine (hL : 0 ≤ L) (hr : 0 ≤ r) (d : ℕ) (he : 4*r ≤ rate (readSize L d)) :
    SquareApprox L (fun _ _ u => Real.sin (r*u d)) := by
  intro ε hε
  have hl := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).comp (tendsto_add_atTop_nat 1)).mul_const
      (2*envelope (readSize L d))
  rw [zero_mul] at hl
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hε)).exists
  exact ⟨_,_,Poly.sineSum r n d,(sine_budget hL hr d he (n+1)).relax hn.le,
    fun _ _ _ _ => sine_error _ _ _⟩

lemma sine_multiplier (hL : 0 ≤ L) (hr : 0 ≤ r) (d : ℕ) (he : 4*r ≤ rate (readSize L d)) :
    Multiplier L (fun _ _ u => Real.sin (r*u d)) :=
  ⟨⟨1,zero_le_one,fun _ _ _ _ => Real.abs_sin_le_one _⟩,
    fun _ hg => (square_sine hL hr d he).weighted hL hg⟩

def folded (r x : ℝ) := Real.arcsin (Real.sin (r*x)) / r

lemma folded_eq {x : ℝ} (hr : 0 < r) (hx : r*|x| ≤ 1) : folded r x = x := by
  have ht : |r*x| ≤ Real.pi/2 := by
    rw [abs_mul,abs_of_pos hr]
    linarith only [hx,Real.two_le_pi]
  rw [folded,Real.arcsin_sin (abs_le.mp ht).1 (abs_le.mp ht).2,mul_div_cancel_left₀ _ hr.ne']

end Chaos

end Subthree.Frob.Residual.Retain
