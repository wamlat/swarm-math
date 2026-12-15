import Subthree.BiasProper

/-! Transport the omitted block and the full-block condition along a bijection of slots. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {A B J K : Type} [Fintype A] [Fintype B]
open Tensor.Rooted
variable {H : J → Ω → ℝ} [DecidableEq A] [DecidableEq B]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
lemma whole_iff {p : A → Prop} {q : B → Prop} (e : A ≃ B) (h : ∀ a, p a ↔ q (e a)) :
    p = whole A ↔ q = whole B := by
  constructor
  · intro he
    funext b
    obtain ⟨a,rfl⟩ := e.surjective b
    exact propext ((h a).symm.trans (by simp [he,whole]))
  intro he
  funext a
  exact propext ((h a).trans (by simp [he,whole]))

omit [DecidableEq A] [DecidableEq B] in
lemma raw_rename {s : A → J} {t : B → J} (e : A ≃ B) (h : ∀ a, t (e a) = s a) :
    rawMoment ν H s = rawMoment ν H t := by
  rw [rawMoment,rawMoment,monomial_rename e h]

omit [DecidableEq A] [DecidableEq B] in
lemma rest_rename {s : A → J} {t : B → J} (e : A ≃ B) (h : ∀ a, t (e a) = s a)
    {p : A → Prop} {q : B → Prop} (he : ∀ a, p a ↔ q (e a)) :
    rawMoment ν H (remainder s p) = rawMoment ν H (remainder t q) :=
  raw_rename (e.subtypeEquiv fun a => not_congr (he a)) fun a => h a.val

end Subthree.Frob.Loeb.Bias
