import Subthree.LoebBoxCorrelation

/-! Finite exponential sums with nonnegative rates and arbitrary real coefficients. The second evaluation inserts the rate in each term. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J K : Type} {H : J → Ω → ℝ} {G : K → Ω → ℝ}
variable {a b x y t : ℝ} {m n : ℕ}

structure ExpSum where
  I : Type
  [fin : Fintype I]
  c : I → ℝ
  rate : I → ℝ
  nonneg : ∀ i, 0 ≤ rate i

attribute [instance] ExpSum.fin

variable (P Q : ExpSum)

def ExpSum.eval (x : ℝ) := ∑ i, P.c i * exp (-(P.rate i * x))
def ExpSum.weight (x : ℝ) := ∑ i, P.c i * P.rate i * exp (-(P.rate i * x))

def ExpSum.single (t : ℝ) (ht : 0 ≤ t) : ExpSum where
  I := Unit
  c _ := 1
  rate _ := t
  nonneg _ := ht

def ExpSum.compl : ExpSum where
  I := Option P.I
  c o := Option.elim o 1 (fun i => -P.c i)
  rate o := Option.elim o 0 P.rate
  nonneg i := by
    cases i with
    | none => exact le_rfl
    | some i => exact P.nonneg i

lemma ExpSum.single_eval (ht : 0 ≤ t) :
    (ExpSum.single t ht).eval x = exp (-(t*x)) := by
  change (∑ _ : Unit, (1:ℝ) * exp (-(t*x))) = _
  simp

lemma ExpSum.single_weight (ht : 0 ≤ t) :
    (ExpSum.single t ht).weight x = t * exp (-(t*x)) := by
  change (∑ _ : Unit, (1:ℝ) * t * exp (-(t*x))) = _
  simp

lemma ExpSum.compl_eval (x : ℝ) : P.compl.eval x = 1 - P.eval x := by
  change (∑ i : Option P.I, P.compl.c i * exp (-(P.compl.rate i*x))) = _
  rw [Fintype.sum_option]
  simp [compl,eval,Option.elim,sub_eq_add_neg]

lemma ExpSum.compl_weight (x : ℝ) : P.compl.weight x = -P.weight x := by
  change (∑ i : Option P.I, P.compl.c i * P.compl.rate i * exp (-(P.compl.rate i*x))) = _
  rw [Fintype.sum_option]
  simp [compl,weight,Option.elim]

end Subthree.Frob.Loeb
