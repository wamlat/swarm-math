import Subthree.LayerTest

/-! Sum the homogeneous bounds to control each output coordinate of a finite polynomial difference. -/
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

variable {T : Coeff W I J} {P : Finset ℕ}

def variation (x : W → Vec I) (T : Coeff W I J) (P : Finset ℕ) (i j : W) :=
  ∑ m ∈ P, T m j*tensorPower m (x i-x j)

def bill (μ : Weights W) (ℓ : ℝ) (T : Coeff W I J) (P : Finset ℕ) (a : J) (j : W) :=
  ∑ m ∈ P, weight ℓ m * (μ.mass j*‖entryVec (T m j) a‖^2)

omit [Fintype J] in
lemma degree_charge (μ : Weights W) (x : W → Vec I) (hl : 0 < ℓ)
    (T : Coeff W I J) (a : J) (j : W) (w : W → ℝ) (m : ℕ) :
    2*(∑ i, w i*(gauss μ x ℓ i j*(T m j*tensorPower m (x i-x j)) a ())) ≤
      ‖combine w (layer μ x ℓ j m)‖^2/weight ℓ m +
        weight ℓ m*(μ.mass j*‖entryVec (T m j) a‖^2) := by
  rw [layer_test]
  apply (pair_young _ _ (weight_pos hl m)).trans_eq
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (μ.nonneg j)]

omit [Fintype J] in
lemma polynomial_charge (μ : Weights W) (x : W → Vec I) (hl : 0 < ℓ)
    (T : Coeff W I J) (P : Finset ℕ) (a : J) (j : W) :
    ColumnCharge (gauss μ x ℓ) (fun i => gauss μ x ℓ i j*variation x T P i j a ())
      (bill μ ℓ T P a j) := by
  intro w
  simp only [variation,Matrix.sum_apply,mul_sum]
  rw [sum_comm]
  have hh := sum_le_sum (s := P) fun m _ => degree_charge μ x hl T a j w m
  rw [sum_add_distrib] at hh
  simpa only [bill,mul_sum] using hh.trans (add_le_add (layer_energy μ x hl j w P) le_rfl)


end Coupling

end Subthree.Frob
