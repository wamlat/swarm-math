import Subthree.SampleFitUpper

/-! Tables on two finite row partitions. Their ranges stay bounded under either improvement. -/
noncomputable section
namespace Subthree.Frob.Tables
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Labels.Samples Cells
open Frob.Residual.Retain.Chaos (clipped clipped_mem)
open scoped Topology Classical
variable {W V L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)] [∀ i, Fintype (L i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {K : ∀ i, W i → V i → ℝ} {M a b ε : ℝ}

structure Table (W V : ℕ → Type) (M : ℝ) where
  left : Level W
  right : Level V
  output : ∀ _i : ℕ, left.Label → right.Label → ℝ
  valid : ∀ i l r, output i l r ∈ Set.Icc (0:ℝ) M

def Table.val (P : Table W V M) (i : ℕ) (x : W i) (y : V i) :=
  P.output i (P.left.tag i x) (P.right.tag i y)

def blank (W V : ℕ → Type) (hM : 0 ≤ M) : Table W V M where
  left := ⟨Unit,fun _ _ => ()⟩
  right := ⟨Unit,fun _ _ => ()⟩
  output _ _ _ := 0
  valid _ _ _ := ⟨le_rfl,hM⟩

def Table.shrink (P : Table W V M) (hM : 0 ≤ M) (a : ℝ) : Table W V M where
  left := P.left
  right := P.right
  output i l r := clipped M (P.output i l r + a * (-P.output i l r))
  valid _ _ _ := clipped_mem hM _

def Table.expand (P : Table W V M) (hM : 0 ≤ M) (a : ℝ)
    (p : ∀ i, W i → Bool) (q : ∀ i, V i → Bool) : Table W V M where
  left := P.left.join ⟨Bool,p⟩
  right := P.right.join ⟨Bool,q⟩
  output i l r := clipped M (P.output i l.1 r.1 + a * (spin l.2 * spin r.2))
  valid _ _ _ := clipped_mem hM _

omit [∀ i, Fintype (W i)] [∀ i, Fintype (V i)] in
lemma Table.mem (P : Table W V M) (i : ℕ) (x : W i) (y : V i) :
    P.val i x y ∈ Set.Icc (0:ℝ) M := P.valid _ _ _

end Subthree.Frob.Tables
