import Subthree.PackedProduct

/-! The sum of a packed vector is a remainder, independent of its
orientation. This also removes the constant offset used to encode
signed components. -/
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

def tally (x : ℕ) := x % (radix-1)

variable {n : ℕ} {f : ℕ → ℕ}

lemma mod_sum {α : Type} {f g : α → ℕ} {m : ℕ} (s : Finset α)
    (he : ∀ i, f i ≡ g i [MOD m]) : (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (he i).add ih

lemma tally_eq (hf : Small n f) (hn : n < 1600) (rev : Bool) :
    tally (encode rev n f) = ∑ i ∈ Finset.range (n+1), f i := by
  have he : radix ≡ 1 [MOD radix-1] := by decide
  have hu : encode rev n f ≡ (∑ i ∈ Finset.range (n+1), f i) [MOD radix-1] := by
    apply mod_sum
    intro i
    simpa only [one_pow,mul_one] using
      (he.pow (if rev then n-i else i)).mul_left (f i)
  unfold Nat.ModEq at hu
  exact hu.trans (Nat.mod_eq_of_lt (lt_of_le_of_lt (hf.sum hn) (by decide : 1600*limit < radix-1)))

def bias : ℕ := 2^45
def den : ℕ := 2^40

def signed (x : ℕ) : ℝ := ((x:ℝ)-bias)/den
def above (x : ℕ) : ℝ := (x:ℝ)/den

def profit (n x y : ℕ) := scalar n x y + (n+1)*bias^2
def charge (x y : ℕ) := bias*(tally x+tally y)

lemma den_pos : 0 < (den : ℝ) := by norm_num [den]

end Packed

end Tables

end Cells

end Sampling

end Subthree.Marginal.Extreme
