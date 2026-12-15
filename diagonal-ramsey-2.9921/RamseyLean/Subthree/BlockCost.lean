import Subthree.PackedBlock

/-! Expressions for the paired score and the loss using packed
integer products and natural number sums. -/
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

def gains (n : ℕ) (A B : Block) (i j k l : Bool) :=
  profit n (A.re i j) (B.re k l) + profit n (A.im i j) (B.im k l)

def costs (A B : Block) (i j k l : Bool) :=
  charge (A.re i j) (B.re k l) + charge (A.im i j) (B.im k l)

def penaltySum (n : ℕ) (A B : Block) := scalar n A.err B.mag + scalar n A.mag B.err

variable {n : ℕ} {A B : Block} {U V : Table}

lemma dot_cost (ha : Decodes n false A U) (hb : Decodes n true B V) (hn : n < 1600)
    (i j k l : Bool) :
    total n (row U i j) (row V k l) =
      ((gains n A B i j k l:ℝ) - costs A B i j k l) / (den:ℝ)^2 := by
  simp only [total,pair,row,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    mul_neg,sub_neg_eq_add,Finset.sum_add_distrib]
  rw [(ha.re i j).center (hb.re k l) hn,(ha.im i j).center (hb.im k l) hn,
    gains,costs,Nat.cast_add,Nat.cast_add]
  ring

lemma loss_cost (ha : Decodes n false A U) (hb : Decodes n true B V) (hn : n < 1600) :
    losses n U V = (penaltySum n A B:ℝ) / (den:ℝ)^2 := by
  unfold losses penalty
  rw [Finset.sum_add_distrib,ha.err.unsigned hb.mag hn,ha.mag.unsigned hb.err hn,
    penaltySum,Nat.cast_add,add_div]

lemma tail_cost (ha : Decodes n false A U) (hb : Decodes n true B V) (h : ℝ) :
    last h n U V = (A.lastMag:ℝ)*B.lastMag*Tables.ratio h n / (den:ℝ)^2 := by
  rw [last,ha.lastMag,hb.lastMag,above,above]
  ring

end Packed

end Tables

end Cells

end Sampling

end Subthree.Marginal.Extreme
