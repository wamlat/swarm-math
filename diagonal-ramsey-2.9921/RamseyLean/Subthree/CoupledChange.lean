import Subthree.ColumnCharges

/-! Column bounds imply a mean-square change estimate under the squared-entry coupling. -/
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

lemma diagonal_change [DecidableEq W] (R : Matrix W W ℝ) (f : W → ℝ) :
    ‖R*Matrix.diagonal f-Matrix.diagonal f*R‖^2 =
      ∑ i, ∑ j, R i j^2*(f j-f i)^2 := by
  rw [norm_square]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm (f i),
    ← mul_sub,mul_pow]

lemma scalar_change (z : PositiveRoot M) (f c : W → ℝ)
    (h : ∀ i j, f j-f i = X i j-X j i)
    (hd : ∀ j, ColumnCharge M (fun i => M i j*X i j) (c j)) :
    ∑ i, ∑ j, z.S i j^2*(f j-f i)^2 ≤ 2*(∑ j, c j) := by
  classical
  have he : Charge z.S (weighted M X) (∑ j, c j) := charge_of_columns z c hd
  have hs : Mᵀ = M := by
    calc
      _ = (z.S*z.S)ᵀ := congrArg transpose z.square.symm
      _ = M := by rw [Matrix.transpose_mul,z.symm,z.square]
  rw [← diagonal_change]
  apply he.commutator z.pos
  rw [z.square]
  exact weighted_difference hs f h

lemma coupled_change (z : PositiveRoot M) (hm : ∀ i, M i i = μ.mass i)
    (f : W → Vec I) (D : W → W → Vec I) (c : I → W → ℝ)
    (h : ∀ i j, f j-f i = D i j-D j i)
    (hd : ∀ a j, ColumnCharge M (fun i => M i j*D i j a ()) (c a j)) :
    (coupling (root_balanced z hm)).mean (fun p => ‖f p.2-f p.1‖^2) ≤
      2*(∑ a, ∑ j, c a j) := by
  have hh (a : I) := scalar_change (X := Matrix.of fun i j => D i j a ()) z
    (fun i => f i a ()) (c a) (fun i j => congrArg (fun u : Vec I => u a ()) (h i j)) (hd a)
  rw [Weights.mean,Fintype.sum_prod_type,mul_sum]
  apply le_trans _ (sum_le_sum fun a _ => hh a)
  simp only [coupling,joint,squares,Matrix.sub_apply,mul_sum]
  rw [sum_comm (s := (univ : Finset I))]
  exact le_of_eq (sum_congr rfl fun _ _ => sum_comm)


end Coupling

end Subthree.Frob
