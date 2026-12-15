import Subthree.KroneckerAlgebra

/-! The swap exchanges the two vector factors of a mixed product.
It is a symmetric contraction on the full ambient coefficient space. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {x y : W → Vec I} {n m k : ℕ} {K₁ K₂ C D : ℝ}

open Padded
variable [DecidableEq I]

def swap (I : Type) [DecidableEq I] : Matrix (I × I) (I × I) ℝ :=
  slot (Equiv.prodComm I I).toEmbedding

omit [Fintype I] in
lemma swap_symm : (swap I)ᵀ = swap I := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [swap,slot,eq_comm,and_comm]

lemma swap_op : Op (swap I) 1 := slot_bound _

omit [Fintype K] in
lemma mul_swap (M : Matrix K (I × I) ℝ) (w : K) (a b : I) :
    (M * swap I) w (a,b) = M w (b,a) :=
  Padded.read (Equiv.prodComm I I).toEmbedding _ _ (b,a)

lemma swap_features (μ : Weights W) (x y : W → Vec I) :
    features μ x y * swap I = features μ y x := by
  ext w ⟨a,b⟩
  rw [mul_swap,feature_entry,feature_entry,mul_comm (x w b ()) (y w a ())]

end Quad
end Subthree.Frob
