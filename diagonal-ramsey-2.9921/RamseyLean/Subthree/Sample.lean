import Subthree.Matrix

/-! Actual graph witnesses yield weighted frames for the transfer. -/
noncomputable section
namespace Subthree
open Overlaps Real Finset
open Overlaps.Cert (Seed Arm)

def tolerance (n : ℕ) := √(1 / √(n:ℝ))

lemma retained_half {n : ℕ} (hn : 100 ≤ n) :
    1/2 ≤ 1 - 4 / ((n:ℝ)-1) / (tolerance n)^2 := by
  have he : (100:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 10 ≤ √(n:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have h1 : 0 < (n:ℝ)-1 := by linarith
  have h2 : 0 < √(n:ℝ) := by linarith
  unfold tolerance
  rw [Real.sq_sqrt (by positivity)]
  field_simp
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]

variable {s : Setting} (P : Plan s)

/-- The three domains are encoded by labels in V. Each column uses
its own simplex, even where its labels coincide with the row labels. -/
structure State where
  V : Type
  [ft : Fintype V]
  [de : DecidableEq V]
  C : Colour V
  W : Finset V
  Y : Finset V
  Z : Finset V
  a : Seed V
  b : Seed V
  K : Scale P
  N : ℕ
  c : ℝ
  big : 100 ≤ K.n
  witness : K.Witness N c C W Y Z a b

attribute [instance] State.ft State.de

namespace State
variable {P} (x : State P)

def red := x.witness.top.armA (Nat.zero_lt_of_lt x.K.hn)
def blue := x.witness.top.armB (Nat.zero_lt_of_lt x.K.hn)
def retained := x.witness.top.good (tolerance x.K.n)
instance decRetained : DecidablePred x.retained := Scale.Maximal.decGood _ _

lemma half : 1/2 ≤ x.witness.top.μ.kept x.retained := by
  have hn : 0 < (x.K.n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt x.K.hn
  exact (retained_half x.big).trans (x.witness.top.retained (by unfold tolerance; positivity))

def law := x.witness.top.μ.restrict x.retained ((by norm_num : (0:ℝ) < 1/2).trans_le x.half)

abbrev count := Fintype.card (Subtype x.retained)
def rows := (Fintype.equivFin (Subtype x.retained)).symm
def label (i : Fin x.count) : x.V := (x.rows i).val

lemma live (i : Fin x.count) : 0 < x.witness.top.μ.mass (x.label i) := (x.rows i).property.1

lemma left (i : Fin x.count) : 0 < x.red.Δ (x.label i) :=
  (x.witness.top.red_stat _).active x.witness.top.pos x.K.hn _ (x.live i)
lemma right (i : Fin x.count) : 0 < x.blue.Δ (x.label i) :=
  (x.witness.top.blue_stat _).active x.witness.top.pos x.K.hn _ (x.live i)

lemma red_degree : Matrix.den x.red ≤ 1 := by
  let st := x.witness.top.red_stat (Nat.zero_lt_of_lt x.K.hn)
  exact Matrix.density_bound _ (st.active x.witness.top.pos x.K.hn)
    (Scale.Maximal.shift st x.witness.top.pos x.K.hn).1

lemma blue_degree : Matrix.den x.blue ≤ 1 := by
  let st := x.witness.top.blue_stat (Nat.zero_lt_of_lt x.K.hn)
  exact Matrix.density_bound _ (st.active x.witness.top.pos x.K.hn)
    (Scale.Maximal.shift st x.witness.top.pos x.K.hn).1

def col (j : Bool) : Ramsey.Column x.count :=
  if j then Matrix.column x.red x.K.n x.label (Nat.zero_lt_of_lt x.K.hn)
  else Matrix.column x.blue x.K.n x.label (Nat.zero_lt_of_lt x.K.hn)

/-- The regular score arrays must come from the analytic decomposition.
The row probabilities, colour and overlap columns are fixed here. -/
def frame (R : Bool → Fin x.count → Fin x.count → ℝ) : Ramsey.Frame where
  n := x.count
  p i := x.law.mass (x.rows i)
  nonneg _ := x.law.nonneg _
  prob := (x.rows.sum_comp x.law.mass).trans x.law.total
  columns := x.col
  regular := R
  colour i j := x.C.edge (x.label i) (x.label j)
  symm i j := x.C.symm (x.label i) (x.label j)

theorem atom (R : Bool → Fin x.count → Fin x.count → ℝ) (i : Fin x.count) :
    (x.frame R).p i ≤ 2*exp (-x.c*x.N) := by
  change x.witness.top.μ.mass (x.label i) / x.witness.top.μ.kept x.retained ≤ _
  rw [div_le_iff₀ ((by norm_num : (0:ℝ) < 1/2).trans_le x.half)]
  apply (x.witness.diffuse (x.label i)).trans
  linarith only [mul_le_mul_of_nonneg_left x.half (exp_pos (-x.c*x.N)).le]

theorem red_error (i : Fin x.count) (y : x.V) :
    |Matrix.L x.red x.K.n (x.label i) y / Matrix.scale x.red x.K.n -
      (x.red.H (x.label i) y / Matrix.den x.red - 1)| ≤ tolerance x.K.n / Matrix.den x.red :=
  Matrix.uniform_error _ _ (x.left i) (Nat.zero_lt_of_lt x.K.hn) (x.rows i).property.2.1 y

theorem blue_error (i : Fin x.count) (y : x.V) :
    |Matrix.L x.blue x.K.n (x.label i) y / Matrix.scale x.blue x.K.n -
      (x.blue.H (x.label i) y / Matrix.den x.blue - 1)| ≤ tolerance x.K.n / Matrix.den x.blue :=
  Matrix.uniform_error _ _ (x.right i) (Nat.zero_lt_of_lt x.K.hn) (x.rows i).property.2.2 y

end State
end Subthree
