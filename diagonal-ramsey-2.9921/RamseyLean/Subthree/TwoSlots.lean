import Subthree.TreeColors

/-! Separate the two coordinates of a leaf and record the complete list of proper nonempty subsets. -/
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

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}


variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}
  {U H : Type} [Fintype U] [Fintype H]

namespace Fork
open Coupling Slots
open Quad (kron flatten kron_op)
open scoped Classical
variable [Nonempty H]
  {L₀ : Matrix J (Bool → H) ℝ} {R₁ : Matrix K (Bool → H) ℝ}
  {X Y : Bool → W → Vec H} {S : Finset (Bool ⊕ Bool)}

def pair (x y : H) : Bool → H
  | false => x
  | true => y

def twoKeys (H : Type) : H × H ≃ (Bool → H) where
  toFun p := pair p.1 p.2
  invFun u := (u false,u true)
  left_inv _ := rfl
  right_inv u := by funext b; cases b <;> rfl

def oneKey {P : Finset Bool} {c : Bool} (hp : P = {c}) (H : Type) : H ≃ Key P H where
  toFun x := fun _ => x
  invFun u := u ⟨c,by simp [hp]⟩
  left_inv _ := rfl
  right_inv u := by
    funext i
    apply congrArg u
    exact Subtype.ext (mem_singleton.mp (hp ▸ i.property)).symm

omit [Nonempty H] [Fintype H] in
lemma one_pick {P : Finset Bool} {c : Bool} (hp : P = {c}) (x : Bool → H) :
    oneKey hp H (x c) = pick P x := by
  apply (oneKey hp H).eq_symm_apply.mp
  rfl

lemma bool_cut (P : Finset Bool) (hp : P ∈ cuts univ) : P = {false} ∨ P = {true} := by
  have hh := cut_lt hp
  rw [card_univ,Fintype.card_bool] at hh
  have he := Finset.card_pos.mpr (cut_left hp)
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp (show P.card = 1 by omega)
  cases b
  · exact Or.inl hb
  · exact Or.inr hb

end Fork

end Localize

end Residual

end Subthree.Frob
