import Subthree.LayerEnergy

/-! A homogeneous polynomial at a column is a pairing against a single Gaussian layer. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

variable {x : W → Vec I} {y : W → Vec J} {z : W → Vec K}

abbrev Coeff (W I J : Type) := ∀ m : ℕ, W → Matrix J (Fin m → I) ℝ

def entryVec (A : Matrix J I ℝ) (a : J) := Tensor.vec fun i => A a i

omit [Fintype J] in
lemma entry_test (A : Matrix J I ℝ) (a : J) (v : Vec I) :
    ⟪v,entryVec A a⟫ = (A*v) a () := by
  rw [entries,Matrix.mul_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma entry_sum (A : Matrix J I ℝ) : ∑ a, ‖entryVec A a‖^2 = ‖A‖^2 := by
  rw [norm_square A]
  simp only [entryVec,squares,Tensor.vec,Matrix.of_apply]

lemma pair_young (u v : Vec K) (hb : 0 < b) :
    2*⟪u,v⟫ ≤ ‖u‖^2/b+b*‖v‖^2 := by
  have he := sq_nonneg (‖u‖-b*‖v‖)
  apply (mul_le_mul_of_nonneg_left (inner_le u v) zero_le_two).trans
  rw [← sub_le_iff_le_add,le_div_iff₀ hb]
  nlinarith only [he]

omit [Fintype J] in
lemma layer_test (μ : Weights W) (x : W → Vec I) (ℓ : ℝ) (j : W) (m : ℕ)
    (A : Matrix J (Fin m → I) ℝ) (a : J) (w : W → ℝ) :
    ∑ i, w i*(gauss μ x ℓ i j*(A*tensorPower m (x i-x j)) a ()) =
      ⟪combine w (layer μ x ℓ j m),√(μ.mass j) • entryVec A a⟫ := by
  rw [combine,sum_inner]
  apply sum_congr rfl
  intro i _
  rw [radial_eq,layer,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
    entry_test]
  ring


end Coupling

end Subthree.Frob
