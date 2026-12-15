import Subthree.PatchEntry
import Subthree.BlockCover

/-! Integer packing in both directions. Each new digit either
appends at the high end or shifts the existing string up one place. -/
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

namespace Vertex

namespace Entry
open Tables Tables.Packed

def pack (rev : Bool) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n+1 => if rev then pack rev f n * radix + f (n+1)
           else pack rev f n + f (n+1)*radix^(n+1)

lemma pack_eq (rev : Bool) (f : ℕ → ℕ) (n : ℕ) :
    pack rev f n = Packed.encode rev n f := by
  induction n with
  | zero => simp [pack,Packed.encode]
  | succ n ih =>
    rw [pack,ih,Packed.encode,Packed.encode,Finset.sum_range_succ _ (n+1)]
    cases rev
    · simp
    simp only [↓reduceIte,tsub_self,pow_zero,mul_one,Finset.sum_mul]
    apply congrArg (· + f (n+1))
    apply Finset.sum_congr rfl
    intro i hi
    have hl := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [show n+1-i = (n-i)+1 by omega,pow_succ,mul_assoc]

def block (W : ℕ → Entry) (rev : Bool) (n : ℕ) : Block where
  re i j := pack rev (fun k => ((W k).value i j).r) n
  im i j := pack rev (fun k => ((W k).value i j).i) n
  mag := pack rev (fun k => (W k).mag) n
  err := pack rev (fun k => (W k).err) n
  lastMag := (W n).mag

def table (W : ℕ → Entry) : Table := fun k => (W k).tile

theorem decodes {W : ℕ → Entry} {n : ℕ} (rev : Bool) (h : ∀ k ≤ n, (W k).Small) :
    Decodes n rev (block W rev n) (table W) := by
  constructor
  · intro i j
    exact ⟨fun k => ((W k).value i j).r,fun k hk => ((h k hk).1 i j).1,
      pack_eq _ _ _,fun k _ => ((W k).value i j).re⟩
  · intro i j
    exact ⟨fun k => ((W k).value i j).i,fun k hk => ((h k hk).1 i j).2,
      pack_eq _ _ _,fun k _ => ((W k).value i j).im⟩
  · exact ⟨fun k => (W k).mag,fun k hk => (h k hk).2.1,pack_eq _ _ _,fun _ _ => rfl⟩
  · exact ⟨fun k => (W k).err,fun k hk => (h k hk).2.2,pack_eq _ _ _,fun _ _ => rfl⟩
  rfl

end Entry

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
