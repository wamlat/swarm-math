import Subthree.ResolveEntry

/-! The ordinary coefficient of a singleton equals its entry before any correction. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

open Tensor Coupling Overlaps Observe Residual

variable {A W I J K : Type} [Fintype A] [DecidableEq A] [Fintype W] [Fintype I]
  [Nonempty I] [Fintype J] [Fintype K] {μ : Weights W} {t u v : W → Table A I}
  {Z : Matrix J (A → I) ℝ} {B C D S : Finset A} {R T : Finset (Finset A)}
  {a b c d H N L₀ : ℝ} {G F : ℕ → ℝ} {r : ℕ}

omit [Fintype I] [Fintype W] in
lemma singleton_row (hb : B.card = 1) (t : W → Table A I) :
    oneRow t B = fun i => t i B := by
  have hn := Finset.card_pos.mp (show 0 < B.card from hb.symm ▸ Nat.zero_lt_one)
  funext i
  apply vec_ext
  intro x
  have h : ∀ C ∈ cuts B, atCoord (t i) x C = (0 : Finset A → ℝ) C := by
    intro C hc
    have hh := cut_lt hc
    have hp := Finset.card_pos.mpr (cut_left hc)
    omega
  have he := change_proper hn h
  rw [show series (0 : Finset A → ℝ) B = 0 from coeff_zero _ hn,Pi.zero_apply,sub_zero,sub_zero] at he
  rw [oneRow,expand_pick,he,atCoord]

structure Seed (μ : Weights W) (t : W → Table A I) (N a : ℝ) (G : ℕ → ℝ) : Prop where
  moment : ∀ B, Envelope μ (oneRow t B) G
  singleton : ∀ B : Finset A, B.card = 1 → energy μ (fun i => t i B) ≤ a*N
  higher : ∀ B : Finset A, B.card ≠ 1 → ∀ i, t i B = 0

end Slots

end Subthree.Frob
