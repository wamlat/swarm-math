import Subthree.RunCollision

/-! A linear bound on the scaled mass of a union of deleted sets. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {f g : W → I → ℝ} {L : W → V → ℝ}
  {a : I → Finset V} {n k m r : ℕ} {C D B b δ η d H : ℝ}
  {G : I → I → Prop} {u : V → I → ℝ} {w : W × W}
variable [DecidableEq V] {U : Finset I} {t : ℝ}

omit [Fintype I] in
lemma union_mass (h : ∀ i ∈ U, ES.mass ν (a i) * n ≤ H) :
    ES.mass ν (U.biUnion a) * n ≤ U.card * H := by
  induction U using Finset.induction_on with
  | empty => simp [ES.mass]
  | @insert i T hi ih =>
    rw [biUnion_insert,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm (_ * H)]
    have he : ES.mass ν (a i ∪ T.biUnion a) ≤ ES.mass ν (a i) + ES.mass ν (T.biUnion a) :=
      (le_add_of_nonneg_right (ES.mass_nn ν (a i ∩ T.biUnion a))).trans_eq sum_union_inter
    apply (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)).trans
    rw [add_mul]
    exact add_le_add (h i (mem_insert_self ..)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

omit [Fintype W] in
lemma loss_union (ν : Weights V) (L : W → V → ℝ) (t : ℝ) (S T : Finset V) (x y : W) :
    masked ν L t (S ∪ T) x y =
      masked ν L t S x y + masked ν L t T x y - masked ν L t (S ∩ T) x y := by
  rw [eq_sub_iff_add_eq,masked,masked,masked,masked,← add_div,← add_div,sum_union_inter]

end Subthree.Labels
