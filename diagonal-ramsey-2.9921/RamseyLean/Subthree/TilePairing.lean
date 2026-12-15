import Subthree.ScaledCorner

/-! Convexity of all paired sums of rounded corner arrays. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Tables

abbrev Table := ℕ → Tile

def pair (u v : ℂ) := (u*conj v).re

def total (n : ℕ) (f g : ℕ → ℂ) :=
  ∑ k ∈ Finset.range (n+1), pair (f k) (g k)

def row (U : Table) (i j : Bool) := fun k => (U k).value i j
def face (U : Table) (r t : ℝ) := fun k => (U k).eval r t
def mix (r : ℝ) (f g : ℕ → ℂ) := fun k => chord r (f k) (g k)

variable {n : ℕ} {r t v w L : ℝ} {U V : Table}

lemma left (n : ℕ) (r : ℝ) (f g h : ℕ → ℂ) :
    total n (mix r f g) h = blend r (total n f h) (total n g h) := by
  simp only [total,blend,mix,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [pair,chord,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma right (n : ℕ) (r : ℝ) (f g h : ℕ → ℂ) :
    total n f (mix r g h) = blend r (total n f g) (total n f h) := by
  simp only [total,blend,mix,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [pair,chord,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  ring

lemma extend (U : Table) (P : (ℕ → ℂ) → Prop)
    (hp : ∀ {t : ℝ}, t ∈ Icc (0:ℝ) 1 → ∀ {f g}, P f → P g → P (mix t f g))
    (h : ∀ i j, P (row U i j)) (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    P (face U r t) :=
  hp hr (hp ht (h false false) (h false true)) (hp ht (h true false) (h true true))

theorem spread (h : ∀ i j k l, L ≤ total n (row U i j) (row V k l))
    (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    L ≤ total n (face U r t) (face V v w) := by
  refine extend U (fun f => L ≤ total n f (face V v w)) ?_ ?_ hr ht
  · intro s hs f g hf hg
    rw [left]
    exact le_blend hs hf hg
  intro i j
  refine extend V (fun f => L ≤ total n (row U i j) f) ?_ (h i j) hv hw
  intro s hs f g hf hg
  rw [right]
  exact le_blend hs hf hg

end Tables

end Cells

end Sampling

end Subthree.Marginal.Extreme
