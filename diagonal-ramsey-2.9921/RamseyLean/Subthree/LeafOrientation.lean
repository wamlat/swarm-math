import Subthree.LeafMap

/-! For either choice of the active slot, the leaf flattening is the transposed form with that slot as output. -/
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

def solo (c : Bool) (H : Type) := oneKey (P := {c}) rfl H

lemma other_set (c : Bool) : ({c} : Finset Bool)ᶜ = {!c} := by
  cases c <;> decide

def other (c : Bool) (H : Type) := oneKey (other_set c) H

omit [Fintype J] [Fintype H] in
lemma solo_pick (c : Bool) (L : Matrix J (H × H) ℝ) (f : Bool → H) (j : J) :
    slice (leaf L) {c} (j,other c H (f (!c))) (solo c H (f c)) = L j (f false,f true) := by
  rw [other,solo,one_pick,one_pick,slice_pick]
  rfl

def node (μ : Weights W) (n : ℝ) (y : W → Vec J) (X : Bool → W → Vec H) :=
  leaf (form μ n y (X false) (X true))

omit [Fintype J] [Fintype H] in
lemma node_slice (μ : Weights W) (n : ℝ) (y : W → Vec J) (X : Bool → W → Vec H)
    (c : Bool) (p : J × H) (q : H) :
    slice (node μ n y X) {c} (Equiv.prodCongr (Equiv.refl J) (other c H) p)
      (solo c H q) = (form μ n (X c) y (X (!c)))ᵀ p q := by
  obtain ⟨j,r⟩ := p
  cases c
  · have he := solo_pick false (form μ n y (X false) (X true)) (pair q r) j
    exact he.trans ((form_flip _ _ _ _ _ _ _ _).trans (form_rotate _ _ _ _ _ _ _ _))
  · have he := solo_pick true (form μ n y (X false) (X true)) (pair r q) j
    exact he.trans (form_rotate _ _ _ _ _ _ _ _)

end Fork

end Localize

end Residual

end Subthree.Frob
