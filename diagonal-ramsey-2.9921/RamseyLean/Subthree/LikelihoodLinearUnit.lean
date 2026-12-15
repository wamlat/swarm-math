import Subthree.LikelihoodCompactShifts

/-! Choose a unit linear direction, including at a zero linear coefficient, and rotate the quadratic coordinates. -/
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
open Ent.Normal (turn turn_meas turn_pair turn_square)
open scoped ENNReal

lemma unit_coordinates {J : Type} [Fintype J] (v : Vec J) (hj : Nonempty J) :
    ∃ z : J → ℝ, (∑ j, (z j)^2) = 1 ∧ ∀ j, ‖v‖ * z j = v j () := by
  rcases eq_or_ne v 0 with hv|hv
  · obtain ⟨j⟩ := hj
    subst v
    exact ⟨fun i => if i = j then 1 else 0,by simp,by simp⟩
  have hh : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  refine ⟨fun j => v j () / ‖v‖,?_,fun j => mul_div_cancel₀ _ hh⟩
  simp only [div_pow,← sum_div,← squares,div_self (pow_ne_zero 2 hh)]

abbrev Sample.Ω := X.I ⊕ X.J → ℝ

def Sample.linear (z : X.J → ℝ) (w : X.Ω) := ∑ j, z j * w (.inr j)

def Sample.rotate (w : X.Ω) := Ent.Normal.turn X.q.Qᵀ (fun i => w (.inl i))

lemma Sample.linear_meas (z : X.J → ℝ) : Measurable (X.linear z) := by
  unfold linear
  fun_prop

lemma Sample.rotate_meas (i : X.I) : Measurable (fun w => X.rotate w i) :=
  (measurable_pi_apply i).comp ((turn_meas X.q.Qᵀ).comp (show Measurable (fun (w : X.Ω) i => w (.inl i)) by fun_prop))

lemma Sample.linear_reading {z : X.J → ℝ} (hz : ∀ j, ‖X.v‖ * z j = X.v j ())
    (w : X.Ω) :
    reading X.v X.matrix w 0 = ‖X.v‖ * X.linear z w := by
  rw [reading,real_inner_comm,entries,linear,mul_sum]
  exact sum_congr rfl fun j _ => by rw [← mul_assoc,hz]; rfl

end Chaos

end Subthree.Frob.Residual.Retain
