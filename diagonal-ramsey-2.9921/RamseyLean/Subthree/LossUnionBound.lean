import Subthree.LossUnionStep

/-! The deviation between a joint deletion and the sum of the individual losses is at most quadratic in the number of positions. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {f g : W → I → ℝ} {L : W → V → ℝ}
  {a : I → Finset V} {n k m r : ℕ} {C D B b δ η d H : ℝ}
  {G : I → I → Prop} {u : V → I → ℝ} {w : W × W}
variable [DecidableEq V] {U : Finset I} {t : ℝ}

omit [Fintype I] [Fintype W] in
theorem union_error (hL : ∀ i y, |L i y| ≤ B*n) (hB : 0 ≤ B) (hn : 0 < (n:ℝ))
    (ht : (n:ℝ) ≤ t) (hh : 0 ≤ H)
    (h : ∀ l ∈ U, ∀ q ∈ U, l ≠ q → ES.mass ν (a l ∩ a q) * n ≤ H)
    (x y : W) :
    |masked ν L t (U.biUnion a) x y - ∑ l ∈ U, masked ν L t (a l) x y| ≤
      B^2 * ((U.card:ℝ)^2 * H) := by
  induction U using Finset.induction_on with
  | empty => simp [masked]
  | @insert l T hl ih =>
    rw [biUnion_insert,loss_union,sum_insert hl,card_insert_of_notMem hl,Nat.cast_add,
      Nat.cast_one,show ∀ a b c d : ℝ, a+b-c-(a+d) = b-d-c from by intros; ring]
    apply union_step_real _ (union_step hL hB hn ht _ x y) hh
    · exact ih fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    intro j hj
    exact h l (mem_insert_self _ _) j (mem_insert_of_mem hj) (by
      intro he; rw [he] at hl; exact hl hj)

end Subthree.Labels
