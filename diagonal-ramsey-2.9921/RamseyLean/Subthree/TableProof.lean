import Subthree.TableTail

/-! The finite dot product certificate, including both truncation
and deterministic rounding of all the corner values. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Tables

def Pass (h : ℝ) (n m : ℕ) (U V : Table) : Prop :=
  ∀ i j k l, (Arithmetic.unit m).v + last h n U V + losses n U V ≤
    total n (row U i j) (row V k l)

def Checked (p : Form) (h : ℝ) (N m : ℕ) (X Y : Cell) : Prop :=
  ∃ n U V, 0 < n ∧ n ≤ N ∧ (∀ k ≤ n, First p h X U k) ∧
    (∀ k ≤ n, Second p h Y V k) ∧ Pass h n m U V

variable {X Y : Cell} {p : Form} {h r t v w : ℝ} {k n N : ℕ} {U V : Table}

variable {d e : Data} {m : ℕ}

theorem Pass.lower (hp : Pass h n m U V) (hh : 0 < h) (hn : 0 < n)
    (hx : ∀ k ≤ n, First p h X U k) (hy : ∀ k ≤ n, Second p h Y V k)
    (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    (Arithmetic.unit m).v ≤ discrete p (X.point r t) (Y.point v w) h n := by
  have hb := (le_sub_iff_add_le.mpr (spread hp hr ht hv hw)).trans
    (sum_lower hx hy hr ht hv hw)
  have hc := tail_bound hh hn (hx _ le_rfl) (hy _ le_rfl) hr ht hv hw
  exact le_sub_iff_add_le.mpr ((add_le_add le_rfl hc).trans hb)

lemma fits (hd : X.contains d) : d.Fits (d.a+d.b) := by
  obtain ⟨r,t,hr,ht,rfl⟩ := hd
  exact ⟨le_blend hr X.ha X.ha',(X.b_mem hr t).1,
    X.scale.subset (blend_mem ht X.scale.le),le_rfl⟩

theorem Checked.lower (hc : Checked p h N m X Y) (hh : 0 < h)
    (hd : X.contains d) (he : Y.contains e) :
    (Arithmetic.unit m).v ≤ discrete p d e h N := by
  obtain ⟨n,U,V,hn,hl,hx,hy,hp⟩ := hc
  apply le_trans _ (discrete_mono p (fits hd) (fits he) hh hn hl)
  obtain ⟨r,t,hr,ht,rfl⟩ := hd
  obtain ⟨v,w,hv,hw,rfl⟩ := he
  exact hp.lower hh hn hx hy hr ht hv hw

end Tables

end Cells

end Sampling

end Subthree.Marginal.Extreme
