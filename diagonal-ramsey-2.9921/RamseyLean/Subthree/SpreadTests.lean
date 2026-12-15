import Subthree.TensorTests

/-! A test on an aligned grouped cut pulls back to a test on the refined split, with identities on the unaffected coordinates. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Retain
variable {W : ℕ → Type} [∀ i, Fintype (W i)] 
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

open Grouping

open Localize.Fork (same_op same_size joinInput identity_op)
open Quad (kron kron_op)
variable {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]
  {g : B ⊕ C ≃ A} {z y : Seq (Slots A I)} {r : ℕ}
  {M₀ N₀ : ∀ i, Mats I J i}

def Test.ident (I : ℕ → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] : Test I I :=
  ⟨fun _ => 1,Eventually.of_forall fun i => identity_op (I i)⟩

variable [∀ i, DecidableEq (I i)]

lemma Light.spread_right (e : D ⊕ E ≃ B) (h : Light n r (refineSlots g e) z)
    (P : Test (Arr C I) (Arr C I)) :
    MatrixLight n r (fun i => Grouping.spread e (mat g (applyRight g g z P) i)) := by
  intro _ _ X hx
  have ht := (MatrixLight.right (M₀ := fun i => Grouping.spread e (mat g z i)) (h.spread e)
    ((Test.ident (Arr E I)).tensor P)) X hx
  apply ht.congr'
  filter_upwards with i
  rw [applied,spread_mul]
  rfl

lemma light_of_spread (u : D ⊕ H ≃ Block B) {q : Unit ⊕ E ≃ H} {e : D ⊕ E ≃ B}
    (hu : Aligned u e q) (h : MatrixLight n r (fun i => Grouping.spread e (mat g z i))) :
    Light n r u (grouped g z) := by
  let Y : Test (Together (Arr E I) (Arr C I)) (Arr H (Ambient C I)) :=
    ⟨fun i => Padded.slot (lastKeys q C (I i)),
      Eventually.of_forall fun _ => Padded.slot_bound _⟩
  intro _ _ X hx
  apply (h _ (hx.right Y)).congr'
  filter_upwards with i
  exact (hu.restrict g (z.val i) (X.val i)).symm

end Retain

end Residual

end Subthree.Frob
