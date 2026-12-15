import Subthree.OuterSound

/-! Every plan used by a block inherits a witness. The only analytic
cost inputs are evaluations of the same regular fee function. -/
namespace Subthree.Numeric
open Real Poisson Ramsey

open Marginal Grid
variable {s : Setting} {P : Plan s} {r : Run P} {L : Lift r} {F : Cost}

def needsJoints (F : Cost) : List Grid.Span → List Joint → Prop
  | [],[] => True
  | s::ss,z::zs => z.needs s F ∧ needsJoints F ss zs
  | _,_ => False

lemma get_joint {ss : List Grid.Span} {zs : List Joint} (h : checkJoints ss zs = true)
    (k : needsJoints F ss zs) {b : Grid.Span} (hb : b ∈ ss) :
    ∃ z : Joint, z.ok b = true ∧ z.needs b F := by
  induction ss generalizing zs with
  | nil => simp at hb
  | cons a ss ih =>
    cases zs with
    | nil => simp [checkJoints] at h
    | cons z zs =>
      simp only [checkJoints,Bool.and_eq_true] at h
      rw [needsJoints] at k
      rcases List.mem_cons.mp hb with rfl|ha
      · exact ⟨z,h.1,k.1⟩
      · exact ih h.2 k.2 ha

namespace Exhibit
variable (e : Exhibit) (b : Grid.Block)

def needs (F : Cost) :=
  e.first.needs b.red F ∧ needsJoints F (spans b) e.inner ∧
  match b.lane,e.other with
  | .low _, none => True
  | .high a _, some w => w.needs a F
  | _,_ => False

theorem covers (hc : L.Calibrated) (hk : Uses L F) (hf : Scales F)
    (ht : e.ok b = true) (hn : e.needs b F)
    {o : Design} {x y : Row} (hu : b.uses o x y)
    (ho : Linked o s) {v : ℝ} (h₀ : 0 ≤ v) (h₁ : v ≤ 1)
    (hi : Interpolates P x y v) : Covered L.a := by
  simp only [ok,Bool.and_eq_true] at ht
  obtain ⟨⟨ha,hb⟩,he⟩ := ht
  obtain ⟨hp,hq,hr⟩ := hn
  rcases hu with ⟨rfl,rfl,rfl⟩|hu
  · exact Or.inl (OuterData.covers hc hk hf ho hi ha hp)
  cases en : b.lane with
  | low cap => simp [en] at hu
  | high blue ss =>
    rw [en] at hu he hr
    rcases hu with ⟨rfl,rfl,rfl⟩|⟨z,hz,rfl,rfl,rfl⟩
    · cases eo : e.other with
      | none => simp [eo] at he
      | some w =>
        rw [eo] at he hr
        exact Or.inl (OuterData.covers (z := w) hc hk hf ho hi he hr)
    · obtain ⟨z',hz',hn'⟩ := get_joint hb hq (b := z) (by simpa [spans,en] using hz)
      exact Or.inr (Joint.covers hc hk hf ho h₀ h₁ hi hz' hn')

end Exhibit

structure Entry where
  block : Grid.Block
  witness : Exhibit
  checked : witness.ok block = true

def Entry.needs (e : Entry) (F : Cost) := e.witness.needs e.block F

end Subthree.Numeric
