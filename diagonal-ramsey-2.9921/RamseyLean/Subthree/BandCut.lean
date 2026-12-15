import Subthree.CompressedTable

/-! Cut the common space at t and retain frequencies with weight at least t squared. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

def cut (n : ℝ) (F : Matrix I I ℝ) := compress F (D.uncut n)

structure Cut (n t : ℝ) (F : Matrix I I ℝ) : Prop where
  power : 0 < n
  level : 0 < t
  high : ∀ l, D.g n l = 0 ∨ t^2 ≤ D.g n l
  projection : IsProj F
  bound : Op (sumGram (D.cut n F)) t
  loss : t^2*‖1-F‖^2 ≤ ‖sumGram (D.uncut n)‖^2

theorem exists_cut (hn : 0 < n) (ht : 0 < t)
    (hh : ∀ l, D.g n l = 0 ∨ t^2 ≤ D.g n l) : ∃ F, D.Cut n t F := by
  obtain ⟨F,hf,ho,he⟩ := small_projection (positive_symm (sumGram_pos (D.uncut n))) ht.le
  exact ⟨F,hn,ht,hh,hf,compress_op hf ht.le ho,he⟩

variable {D}
namespace Cut
variable (h : D.Cut n t F)
include h

lemma symm (l : I × I) : (D.cut n F l)ᵀ = D.cut n F l :=
  compress_symm h.projection (D.uncut_symm n) _

lemma trace : (sumGram (D.cut n F)).trace ≤ n^2*D.mass :=
  (compress_trace h.projection (D.uncut n)).trans_eq (D.uncut_trace n)

lemma norm (hp : Prior μ x n d b a C) :
    ‖sumGram (D.cut n F)‖ ≤ b*n * ‖encode μ μ D.N‖ :=
  (compress_norm h.projection (D.uncut n)).trans (D.compression_bound hp)

lemma gram : (Matrix.diagonal (fun l => D.g n l ^ 2) -
    (table (D.cut n F))ᵀ * table (D.cut n F)).PosSemidef := by
  rw [← D.uncut_diagonal]
  exact compress_gram h.projection _

end Cut


end Band

end Residual

end Subthree.Frob
