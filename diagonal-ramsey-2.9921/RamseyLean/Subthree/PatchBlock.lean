import Subthree.EntryPack

/-! From two shared cumulant tables to a packed table of eight
coordinates, one modulus bound and one error allowance. -/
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

open Tables

def Grid.Matches (G : Grid) (p : Form) (s : ℕ) (rev : Bool) :=
  G.h = s ∧ G.param = (if rev then p.t else p.s) ∧
    G.offset = (if rev then 0 else p.z)

namespace Patch
variable {P : Patch} {G : Grid} {p : Form} {X : Cell}
  {s n : ℕ} {m f : ℕ → ℕ} {rev : Bool}

def block (P : Patch) (G : Grid) (rev : Bool) (n : ℕ) (m f : ℕ → ℕ) :=
  Entry.block (P.row G rev m f) rev n

theorem Fits.ready (h : P.Fits G X n) (hc : Control G X n m f)
    (hp : G.Matches p s rev) : Packed.Ready p s n rev X (P.block G rev n m f) := by
  refine ⟨Entry.table (P.row G rev m f),Entry.decodes rev (fun _ hk => h.small hc rev hk),?_⟩
  intro k hk
  have he := h.accurate hc rev hk
  obtain ⟨hh,ha,hz⟩ := hp
  cases rev
  · change G.param = p.s at ha
    change G.offset = p.z at hz
    simp only [Grid.factor,Grid.axis,Grid.freq,mult,Bool.false_eq_true,↓reduceIte,
      Complex.ofReal_one,one_mul,ha,hz,hh] at he
    exact he
  change G.param = p.t at ha
  change G.offset = 0 at hz
  simp only [Grid.factor,Grid.axis,Grid.freq,mult,↓reduceIte,ha,hz,hh,phaseAt,zero_mul,
    Complex.ofReal_zero,neg_zero,Complex.exp_zero,mul_one] at he
  exact he

theorem leaf {Q : Patch} {H : Grid} {Y : Cell} {N u : ℕ} {v w : ℕ → ℕ}
    (hn : 0 < n) (hl : n ≤ N) (hx : P.Fits G X n) (hy : Q.Fits H Y n)
    (hp : G.Matches p s false) (hq : H.Matches p s true)
    (hc : Control G X n m f) (hd : Control H Y n v w)
    (ht : Packed.check s n u (P.block G false n m f) (Q.block H true n v w) = true) :
    Packed.Cover p s N u X Y :=
  .leaf ⟨n,_,_,hn,hl,hx.ready hc hp,hy.ready hd hq,ht⟩

end Patch

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
