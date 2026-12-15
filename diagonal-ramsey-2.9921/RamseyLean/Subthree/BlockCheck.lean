import Subthree.BlockCost

/-! A natural number comparison for every pair of corners. The
step is specified in thousandths. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Tables

namespace Packed

def step (j : ℕ) := (j:ℝ) / 1000
def normDen (j n : ℕ) := j^2*n
def normNum (j n : ℕ) := 250000+(j*n)^2
def goal (m : ℕ) := m*2^34

def test (s n m : ℕ) (A B : Block) (i j k l : Bool) : Bool :=
  decide ((goal m + penaltySum n A B + costs A B i j k l)*normDen s n +
    A.lastMag*B.lastMag*normNum s n ≤ gains n A B i j k l*normDen s n)

def both (f : Bool → Bool) := f false && f true

def check (s n m : ℕ) (A B : Block) :=
  both fun i => both fun j => both fun k => both fun l => test s n m A B i j k l

lemma both_ok {f : Bool → Bool} (h : both f = true) (i : Bool) : f i = true := by
  rw [both,Bool.and_eq_true] at h
  cases i
  · exact h.1
  exact h.2

lemma unit_val (m : ℕ) : (Arithmetic.unit m).v = (goal m:ℝ) / (den:ℝ)^2 := by
  rw [Arithmetic.unit,Arithmetic.ratio_val,goal,den]
  push_cast
  ring

lemma step_ratio (s n : ℕ) :
    Tables.ratio (step s) n = (normNum s n:ℝ) / normDen s n := by
  unfold Tables.ratio step normNum normDen
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

variable {s n m : ℕ} {A B : Block} {U V : Table}

lemma test_real {i j k l : Bool} (hs : 0 < s) (hn : 0 < n)
    (ht : test s n m A B i j k l = true) :
    (goal m:ℝ) + (A.lastMag:ℝ)*B.lastMag*Tables.ratio (step s) n + penaltySum n A B ≤
      (gains n A B i j k l:ℝ) - costs A B i j k l := by
  have hd : 0 < (normDen s n:ℝ) := by unfold normDen; positivity
  have hu := of_decide_eq_true ht
  have hv : ((goal m:ℝ) + penaltySum n A B + costs A B i j k l)*normDen s n +
      (A.lastMag:ℝ)*B.lastMag*normNum s n ≤ (gains n A B i j k l:ℝ)*normDen s n := by
    exact_mod_cast hu
  rw [step_ratio,← mul_div_assoc]
  apply (mul_le_mul_iff_left₀ hd).mp
  rw [add_mul,add_mul,div_mul_cancel₀ _ hd.ne']
  linarith only [hv]

theorem check_ok (ha : Decodes n false A U) (hb : Decodes n true B V)
    (hs : 0 < s) (hn : 0 < n) (ht : n < 1600) (hc : check s n m A B = true) :
    Pass (step s) n m U V := by
  intro i j k l
  have he := both_ok (both_ok (both_ok (both_ok hc i) j) k) l
  rw [unit_val,tail_cost ha hb,loss_cost ha hb ht,dot_cost ha hb ht,
    ← add_div,← add_div]
  exact div_le_div_of_nonneg_right (test_real hs hn he) (sq_nonneg _)

end Packed

end Tables

end Cells

end Sampling

end Subthree.Marginal.Extreme
