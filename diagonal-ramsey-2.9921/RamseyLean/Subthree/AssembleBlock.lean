import Subthree.PackedExpenses

/-! Reconstructing the block at any permitted cutoff from separately
certified columns. -/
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

namespace Cache
open Tables

open Curve

lemma block_ext {A B : Packed.Block}
    (hr : ∀ i j, A.re i j = B.re i j) (hi : ∀ i j, A.im i j = B.im i j)
    (hm : A.mag = B.mag) (he : A.err = B.err) (hl : A.lastMag = B.lastMag) : A = B := by
  have h1 := funext fun i => funext (hr i)
  have h2 := funext fun i => funext (hi i)
  cases A
  cases B
  simp_all

variable {G : Grid} {rev : Bool} {V : Quartet} {n N : ℕ} {B : Box} {L : Logs}
  {X : Cell} {f : ℕ → ℕ} {A : Expenses} {p : Form} {s : ℕ}

theorem Shares.block_eq (h : Shares V (B.patch L) G rev N)
    (hc : B.Certified G L N) (hx : B.Matches X) (hn : n ≤ N)
    (ha : A = costs G rev V f N) (hf : ∀ i ≤ N, f i = B.allowance G L i) :
    assemble G rev V A N n = B.block G L rev n := by
  have ht := h.shrink hn
  have hs (k : ℕ) (hk : k ≤ N) := (hc.fits hx).small (hc.control hx) rev hk
  rw [ha,h.costs_eq hf]
  apply block_ext
  · exact fun i j => (ht i j).re
  · exact fun i j => (ht i j).im
  · exact prefixAt_pack rev (fun k hk => (hs k hk).2.1) hn
  · exact prefixAt_pack rev (fun k hk => (hs k hk).2.2) hn
  exact h.mag hn

theorem Shares.ready (h : Shares V (B.patch L) G rev N)
    (hc : B.Certified G L N) (hx : B.Matches X) (hn : n ≤ N)
    (ha : A = costs G rev V f N) (hf : ∀ i ≤ N, f i = B.allowance G L i)
    (hp : G.Matches p s rev) :
    Packed.Ready p s n rev X (assemble G rev V A N n) := by
  rw [h.block_eq hc hx hn ha hf]
  exact (hc.shrink hn).ready hx hp

lemma Shares.certified (h : Shares V (B.patch L) G rev N)
    (he : B.c+B.d = 2*B.slice.m) (hm : G.Known N B.slice.m L.m) :
    B.Certified G L N := by
  have h0 := h false false
  exact ⟨h0.2.grid.shrink h0.1,h0.2.mesh,h0.2.mass,(h true false).2.mass,
    he,h0.known,(h false true).known,hm⟩

end Cache

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
