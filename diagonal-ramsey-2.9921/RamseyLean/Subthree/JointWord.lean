import Subthree.SumKeys

/-! Both the complete assignment and the product of active coordinates factor across the two branches. -/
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

variable [Nonempty H]

omit [Fintype H] in
lemma joint_whole (h : P.disjSum Q = S) (u : Key P H) (v : Key Q H)
    (s : Key Pᶜ H) (t : Key Qᶜ H) :
    whole S H (jointKeys h H (u,v),jointKeys (joint_compl h) H (s,t)) =
      Sum.elim (whole P H (u,s)) (whole Q H (v,t)) := by
  apply (whole S H).eq_symm_apply.mp
  rw [whole_symm,← joint_pick h,← joint_pick (joint_compl h),whole_left,whole_left,
    whole_right,whole_right]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype H] [Fintype W] in
lemma joint_partial (h : P.disjSum Q = S) (X : A → W → Vec H) (Y : B → W → Vec H)
    (i : W) (p : Key P H × Key Q H) :
    partialWord (Sum.elim X Y) S i (jointKeys h H p) () =
      prodVec (partialWord X P i) (partialWord Y Q i) p () := by
  obtain ⟨u,v⟩ := p
  obtain ⟨a,rfl⟩ := pick_surj P u
  obtain ⟨b,rfl⟩ := pick_surj Q v
  rw [joint_pick,partial_pick,← h,Finset.prod_disjSum]
  change _ = partialWord X P i (pick P a) () * partialWord Y Q i (pick Q b) ()
  rw [partial_pick,partial_pick]
  rfl

end Fork

end Localize

end Residual

end Subthree.Frob
