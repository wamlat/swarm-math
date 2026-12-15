import Subthree.ChaosConvolution

/-! Transport the pairing and its weighted sum under a renaming of the slots. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Wick
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B D K I J S T : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype K]
  [Fintype I] [Fintype J] [Fintype S] [Fintype T] [DecidableEq A] [DecidableEq B]
  [DecidableEq D] [DecidableEq K] [DecidableEq I] [DecidableEq J]
  {c d : A → A → ℝ}

def transport (e : A ≃ B) (m : Matching A) : Matching B :=
  ⟨fun b => e (m.val (e.symm b)),matching_of_involution
    (fun b h => partner_ne m (e.symm b) (e.injective (h.trans (e.apply_symm_apply b).symm)))
    (fun b => by simp only [Equiv.symm_apply_apply,partner_twice,Equiv.apply_symm_apply])⟩

def matchEquiv (e : A ≃ B) : Matching A ≃ Matching B where
  toFun := transport e
  invFun := transport e.symm
  left_inv m := by
    apply Subtype.ext
    funext a
    simp [transport]
  right_inv m := by
    apply Subtype.ext
    funext b
    simp [transport]

theorem paired_congr (e : A ≃ B) {v : B → B → ℝ}
    (hv : ∀ i j, v i j = v j i) (he : ∀ a b, c a b = v (e a) (e b)) :
    paired c = paired v := by
  have hc (a b) : c a b = c b a := by rw [he,he,hv]
  unfold paired
  rw [← (matchEquiv e).sum_comp]
  apply sum_congr rfl
  intro m _
  rw [← oriented_product (slotNumber ∘ e) (slot_inj.comp e.injective) hc,
    ← oriented_product slotNumber slot_inj hv,← e.prod_comp]
  apply prod_congr rfl
  intro i _
  simp only [oriented,Function.comp_apply,matchEquiv,Equiv.coe_fn_mk,transport,
    Equiv.symm_apply_apply,he]


end Chaos

end Subthree.Frob.Residual.Retain
