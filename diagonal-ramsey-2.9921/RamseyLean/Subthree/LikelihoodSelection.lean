import Subthree.LikelihoodSelectorCross

/-! Reverse the linear direction if needed. A subframe on any nonnegative quadratic coordinates is an admissible profile. -/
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
variable {z : X.J → ℝ} {s₀ : ℝ}
variable {X} {w : X.Ω → ℝ}
variable (D : Pick X d)

def Pick.profile (z : X.J → ℝ) (e : Fin n ↪ X.I)
    (hp : ∀ i, 0 ≤ D.theta (e i)) : Regular.Profile where
  n := n
  b := |D.bias z|
  θ i := D.theta (e i)
  hb := abs_nonneg _
  hθ := hp

theorem Pick.selection (hd : 0 < d) {z : X.J → ℝ} (hz : ∑ j, (z j)^2 = 1)
    (e : Fin n ↪ X.I) (hp : ∀ i, 0 ≤ D.theta (e i)) :
    Nonempty (Regular.Selection (D.profile z e hp) d) := by
  obtain ⟨r,hr,hb⟩ : ∃ r : ℝ, r^2 = 1 ∧ r * D.bias z = |D.bias z| := by
    rcases le_total 0 (D.bias z) with h|h
    · exact ⟨1,by norm_num,by rw [one_mul,abs_of_nonneg h]⟩
    exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos h]⟩
  let G := X.frame hz e hr
  refine ⟨⟨G,G.moments,D.H,ae_of_all X.law D.bound,
    ⟨D.mass.finite,D.mass.value⟩,?_⟩⟩
  intro c v a
  have hh := D.cross hd z c (v*r) e a
  simp only [mul_assoc v r,hb] at hh
  exact ⟨hh.finite,hh.value⟩

theorem Pick.unit (hd : 0 < d) (i : X.I) : D.theta i ≤ 1 := by
  have ht := (D.coordinate hd i).mono D.mass fun w =>
    mul_le_of_le_one_right (D.bound w).1 (show X.centered i w ≤ 1 from
      sub_le_self _ (sq_nonneg _))
  exact (mul_le_mul_iff_right₀ hd).mp (ht.trans_eq (mul_one d).symm)

end Chaos

end Subthree.Frob.Residual.Retain
