import Subthree.PivotCompression

/-! Common data for the constant, restricted and projected pivot factors in a graph run. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor

abbrev RowMap (i : ℕ) := Matrix (R.Row i) (R.Row i) ℝ
abbrev Array2 := ∀ i, R.Row i → R.Col i → ℝ

def code (j : Bool) (i : ℕ) (g : R.Row i → R.Col i → ℝ) :=
  encode (R.rowWeights i) (R.columnWeights j i) g

structure Factor (j : Bool) where
  g : R.Array2
  D : ∀ i, R.RowMap i
  nn : ∀ᶠ i in U, ∀ v y, 0 ≤ g i v y
  powers : Powers R.rowWeights (R.columnWeights j) g
  contraction : ∀ᶠ i in U, Op (D i) 1
  mixed : Invisible R.pwr (fun i => R.code j i (fun v y => g i v y - 1) -
    D i * R.code j i (R.normalized j i))

variable {R} {j : Bool}

def Factor.linear (a : R.Factor j) (i : ℕ) (y : R.Col i) := a.D i * R.linearColumn j i y

theorem Factor.expansion (a : R.Factor j) :
    Expansion (R.columnWeights j) R.pwr (fun i => column (R.rowWeights i) (a.g i))
      (fun i => base (R.rowWeights i)) a.linear :=
  expansion_of_mixed a.powers (R.normalized_powers j) (R.linear_fourth j) a.contraction a.mixed

variable (R) (j : Bool)

def constantFactor : R.Factor j where
  g := fun _ _ _ => 1
  D := fun _ => 0
  nn := .of_forall fun _ _ _ => zero_le_one
  powers := Powers.uniform (B := 1) (.of_forall fun _ _ _ => (abs_one : |(1:ℝ)| = 1).le) _ _
  contraction := .of_forall fun _ _ _ X => by simp
  mixed := by
    apply Invisible.of_norm
    have he (i : ℕ) : R.code j i (fun _ _ => 0) = 0 := by
      ext
      simp [code,encode]
    simp [he,Matrix.zero_mul]

end Subthree.Run
