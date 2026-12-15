import Subthree.CumulantCheck

/-! Packed candidate logarithms. No claim about the source of
these digits is used. All entries, including frequency zero, are
verified by the same kernel expression. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Values

namespace Series

def extract (packed k : ℕ) : Ticket :=
  let w := packed >>> (192*k)
  ⟨w % (2^96), (w >>> 96) % (2^96)⟩

def certify (s h c n packed : ℕ) : Bool :=
  (List.range (n+1)).all fun k => (extract packed k).check (frequency s h k) c

def entry (s h c packed k : ℕ) :=
  (extract packed k).kernel (frequency s h k) c

def Accurate (s h c n packed : ℕ) : Prop :=
  ∀ k ≤ n, ‖(entry s h c packed k).v -
    H (Kernel.line ((s:ℝ)/1000) ((h:ℝ)/1000*k)) (val c)‖ ≤ 1/400000000000

theorem certified {s h c n packed : ℕ} (hs : s ≤ 1000) (ht : certify s h c n packed = true) :
    Accurate s h c n packed := by
  intro k hk
  have he := List.all_eq_true.mp ht k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hu := Ticket.sound he
  rw [← frequency_eq hs,← prec_lt]
  exact hu

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
