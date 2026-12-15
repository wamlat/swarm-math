import Subthree.Restriction
import Subthree.Sample

/-! Apply the subset inequality to each active arm at the graph maximum. -/
noncomputable section
namespace Subthree.Scale
open Overlaps Real Finset Variation
open Overlaps.Cert (Seed allowed)
variable {V : Type} [Fintype V] [DecidableEq V] {s : Setting} {P : Plan s}
  {K : Scale P} {C : Colour V} {Y Z : Finset V} {a b : Seed V}

lemma red_exp (K : Scale P) : K.r*(1+K.x) = K.n := by
  rw [mul_add,mul_one,K.rx,r,sub_add_cancel]
lemma blue_exp (K : Scale P) (hu : 0 < s.u) : K.b*(1+K.y) = K.n := by
  rw [mul_add,mul_one,K.by_eq,b,ite_eq_right hu.ne',sub_add_cancel]
lemma active_loss (K : Scale P) (hu : 0 < s.u) : K.d = K.δ := by
  rw [d,ite_eq_right hu.ne']

namespace Maximal
variable (h : K.Maximal C Y Z a b)
include h
lemma move_carriers (a' b' : Seed V) (h₁ : allowed Y K.r a') (h₂ : allowed Z K.b b')
    {E F : Finset V} (ha : a'.1.carried E) (hb : b'.1.carried F) :
    K.total C Y Z a' b' ≤ K.total C Y Z a b * exp
      ((a'.1.penaltyLog K.r K.x - a.1.penaltyLog K.r K.x) +
       (b'.1.penaltyLog K.b K.y - b.1.penaltyLog K.b K.y) +
       (K.δ*(log E.card-log (support a).card) + K.d*(log F.card-log (support b).card))) := by
  have he := K.loss_le a' b' ha hb
  apply le_of_mul_le_mul_right _ (exp_pos (-K.pen a' b'))
  apply (h.top a' b' h₁ h₂).trans
  rw [mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  rw [exp_le_exp]
  unfold pen normCost
  unfold loss at he ⊢
  linarith only [he]

lemma red_support (E : Finset V) (hE : 0 < massOn (a.1.escort (1+K.x)) E) :
    (1/s.w)*log (massOn (a.1.escort (1+K.x)) E) ≤ K.δ*(log E.card-log (support a).card) := by
  rw [← K.rx]
  apply restriction (h.red_stat (Nat.zero_lt_of_lt K.hn)) K.hn h.pos K.xp K.red_exp E hE
  intro ν hv hs
  let a' : Seed V := (ν,a.2)
  have ha : allowed Y K.r a' := fun hr i hi => hs i (h.left hr i hi)
  have he := h.move_carriers a' b ha h.right (show a'.1.carried E from hv) (carried b)
  rw [sub_self,add_zero,sub_self,mul_zero,add_zero] at he
  apply le_trans _ he
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ Y ∧ i ∈ Z
  · simp only [entry,leftOther,hi]
    exact mul_comm _ _
  · simp [entry,leftOther,hi]

lemma blue_support (hu : 0 < s.u) (E : Finset V) (hE : 0 < massOn (b.1.escort (1+K.y)) E) :
    (s.u/s.w)*log (massOn (b.1.escort (1+K.y)) E) ≤ K.δ*(log E.card-log (support b).card) := by
  rw [← K.by_eq,← K.active_loss hu]
  apply restriction (h.blue_stat (Nat.zero_lt_of_lt K.hn)) K.hn h.pos K.yp (K.blue_exp hu) E hE
  intro ν hv hs
  let b' : Seed V := (ν,b.2)
  have hb : allowed Z K.b b' := fun hr i hi => hs i (h.right hr i hi)
  have he := h.move_carriers a b' h.left hb (carried a) (show b'.1.carried E from hv)
  rw [sub_self,zero_add,sub_self,mul_zero,zero_add] at he
  apply le_trans _ he
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ Y ∧ i ∈ Z
  · simp only [entry,rightOther,hi]
    rfl
  · simp [entry,rightOther,hi]

end Maximal
end Subthree.Scale
