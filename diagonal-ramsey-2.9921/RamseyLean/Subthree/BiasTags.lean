import Subthree.BiasRename

/-! A binary word is determined up to relabelling by its two multiplicities. -/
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
variable {s : A → Bool} {r n : ℕ}


def mult (s : A → Bool) (j : Bool) := Fintype.card {a // s a = j}

def tags (r n : ℕ) : Fin r ⊕ Fin n → Bool := Sum.elim (fun _ => true) (fun _ => false)

omit [DecidableEq A] in
theorem tag_equiv (hr : mult s true = r) (hn : mult s false = n) :
    ∃ e : (Fin r ⊕ Fin n) ≃ A, ∀ a, s (e a) = tags r n a := by
  let e : Fin r ≃ {a // s a = true} := Fintype.equivOfCardEq ((Fintype.card_fin r).trans hr.symm)
  let f : Fin n ≃ {a // s a = false} := Fintype.equivOfCardEq ((Fintype.card_fin n).trans hn.symm)
  let g : {a // s a = false} ≃ {a // ¬s a = true} :=
    Equiv.subtypeEquivRight (fun a => by simp)
  refine ⟨(Equiv.sumCongr e (f.trans g)).trans (Equiv.sumCompl (fun a => s a = true)),?_⟩
  rintro (i|i)
  · exact (e i).property
  exact (f i).property

theorem tag_cumulant {L : Bool → Ω → ℝ} (hm : MomentLaw ν L)
    (hr : mult s true = r) (hn : mult s false = n) :
    cumulant ν L s = cumulant ν L (tags r n) := by
  obtain ⟨e,he⟩ := tag_equiv hr hn
  exact (rename hm e he).symm

end Subthree.Frob.Loeb.Bias
