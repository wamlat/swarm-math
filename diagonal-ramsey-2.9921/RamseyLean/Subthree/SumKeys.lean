import Subthree.GraftSymmetry

/-! Coordinates on a disjoint sum factor into the coordinates on the two summands. -/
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
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {P : Finset A} {Q : Finset B} {S : Finset (A ⊕ B)}

def jointKeys (h : P.disjSum Q = S) (H : Type) : Key P H × Key Q H ≃ Key S H where
  toFun p
    | ⟨.inl i,hi⟩ => p.1 ⟨i,inl_mem_disjSum.mp (h.symm ▸ hi)⟩
    | ⟨.inr j,hj⟩ => p.2 ⟨j,inr_mem_disjSum.mp (h.symm ▸ hj)⟩
  invFun q := (fun i => q ⟨.inl i.val,h ▸ inl_mem_disjSum.mpr i.property⟩,
    fun j => q ⟨.inr j.val,h ▸ inr_mem_disjSum.mpr j.property⟩)
  left_inv _ := rfl
  right_inv q := by
    funext l
    obtain ⟨i|j,_⟩ := l <;> rfl

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype H] in
lemma joint_pick (h : P.disjSum Q = S) (x : A → H) (y : B → H) :
    jointKeys h H (pick P x,pick Q y) = pick S (Sum.elim x y) := by
  funext l
  obtain ⟨i|j,_⟩ := l <;> rfl

lemma joint_compl (h : P.disjSum Q = S) : Pᶜ.disjSum Qᶜ = Sᶜ := by
  subst S
  ext l
  cases l <;> simp

end Fork

end Localize

end Residual

end Subthree.Frob
