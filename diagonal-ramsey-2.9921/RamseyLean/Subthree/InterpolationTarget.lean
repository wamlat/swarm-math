import Subthree.ListAccuracy

/-! Choose a scale for any requested row accuracy, uniformly over all ambient dimensions. -/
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

open Ent Observe
variable {x y : W → Vec I} {f : W → ℝ} {n m : ℕ}

variable {σ : Weights (Fin n → W)} {R₀ : Matrix (Fin n → W) (Fin n → W) ℝ}
  {C : ℝ}

variable {N B : ℝ} {u₀ : (Fin n → W) → Vec J} {y₀ : (Fin n → W) → Vec I}
  {T : Coeff (Fin n → W) J I} {P : Finset ℕ}

def Witness (μ : Weights W) (N B L₀ : ℝ) (n m : ℕ) (x y : W → Vec I) :=
  ∃ (J : Type) (_ : Fintype J) (y₀ : (Fin n → W) → Vec I)
    (u₀ : (Fin n → W) → Vec J) (T : Coeff (Fin n → W) J I) (P : Finset ℕ),
      Budget μ N B L₀ m y₀ u₀ T P ∧ Accurate μ N B L₀ x y y₀

variable {L₀ δ : ℝ}

def Target (s B C c δ : ℝ) (m : ℕ) := 2 ≤ s ∧ rowPrice B C c m < δ^2*s

lemma target_exists (hδ : 0 < δ) (B C c : ℝ) (m : ℕ) :
    ∃ s, Target s B C c δ m := by
  let a := rowPrice B C c m/δ^2
  exact ⟨max 2 (a+1),le_max_left _ _,(div_lt_iff₀' (by positivity : 0 < δ^2)).mp
    ((lt_add_one a).trans_le (le_max_right _ _))⟩

theorem Witness.small (hw : Witness μ N B L₀ n m x y)
    (hx : Source μ x N c C) (hδ : 0 < δ) (ht : Target s B C c δ m)
    (h : Schedule n N s L₀ m) :
    |rowSignal μ x y| < δ*N := by
  obtain ⟨J,_,y₀,u₀,T,P,hb,ha⟩ := hw
  have hn := h.size
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [sq_abs,mul_pow]
  apply (h.row_bound hx hb ha).trans_lt
  rw [div_lt_iff₀ h.pos]
  exact (mul_lt_mul_of_pos_right ht.2 (sq_pos_of_pos hn)).trans_eq (by ring)


end Coupling

end Subthree.Frob
