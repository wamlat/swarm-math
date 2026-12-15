import Subthree.PackedSigned

/-! The relation between an integer block and the real-valued
vertex table it encodes. -/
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

structure Block where
  re : Bool → Bool → ℕ
  im : Bool → Bool → ℕ
  mag : ℕ
  err : ℕ
  lastMag : ℕ

def Holds (n : ℕ) (rev : Bool) (x : ℕ) (q : ℕ → ℝ) (v : ℕ → ℝ) : Prop :=
  ∃ f, Small n f ∧ x = encode rev n f ∧ ∀ i ≤ n, v i = q (f i)

structure Decodes (n : ℕ) (rev : Bool) (D : Block) (U : Table) : Prop where
  re : ∀ i j, Holds n rev (D.re i j) signed (fun k => ((U k).value i j).re)
  im : ∀ i j, Holds n rev (D.im i j) signed (fun k => ((U k).value i j).im)
  mag : Holds n rev D.mag above (fun k => (U k).mag)
  err : Holds n rev D.err above (fun k => (U k).err)
  lastMag : (U n).mag = above D.lastMag

variable {n x y : ℕ} {u v : ℕ → ℝ}

lemma Holds.unsigned (hu : Holds n false x above u) (hv : Holds n true y above v)
    (hn : n < 1600) :
    (∑ i ∈ Finset.range (n+1), u i*v i) = (scalar n x y:ℝ) / (den:ℝ)^2 := by
  obtain ⟨f,hf,rfl,he⟩ := hu
  obtain ⟨g,hg,rfl,hh⟩ := hv
  rw [← unsigned_dot hf hg hn]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [he i h,hh i h]

lemma Holds.center (hu : Holds n false x signed u) (hv : Holds n true y signed v)
    (hn : n < 1600) :
    (∑ i ∈ Finset.range (n+1), u i*v i) =
      ((profit n x y:ℝ) - charge x y) / (den:ℝ)^2 := by
  obtain ⟨f,hf,rfl,he⟩ := hu
  obtain ⟨g,hg,rfl,hh⟩ := hv
  rw [← signed_dot hf hg hn]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [he i h,hh i h]

end Packed

end Tables

end Cells

end Sampling

end Subthree.Marginal.Extreme
