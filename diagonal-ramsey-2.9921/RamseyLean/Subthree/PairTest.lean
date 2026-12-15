import Subthree.Material

/-! Read the Fourier row and apply a two-column certificate in its
specified orientation. The larger-variance colour is j. -/
namespace Subthree.Numeric
open Real Poisson Ramsey

open Marginal Poisson

lemma get_mem {α : Type} {l : List α} (a : α) {i : ℕ} (hi : i < l.length) :
    l.getD i a ∈ l := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

namespace Trial
variable (t : Trial)

theorem sound {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
    {a : Model Ω M} {x y : Site} {i : Band} {j : Bool} (hx : Within a true x)
    (hy : Within a false y) (hk : t.costs a j) (h : t.ok x y i j = true) :
    ∃ b, Certificate a b ∧ ∃ r ∈ pairs, r.band = i ∧ r.Matches j b := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hi,hb⟩,hp⟩,ho⟩ := h
  have h₁ := Within.price (c := (t.duo j).x) hx hy (exp_pos _)
    (shift_ok (light t.row j) 200) hk.1
  have h₂ := Within.price (c := (t.duo j).y) hy hx (exp_pos _)
    (shift_ok (light t.row (!j)) 200) hk.2
  obtain ⟨b,hc,hx',hy',hu,hv,he⟩ := (t.duo j).sound h₁ h₂ ho
  refine ⟨b,hc,t.row,get_mem _ hi,hb,he.trans_le ?_,?_⟩
  · simpa [scaled_eq,PairRow.bound] using Q.le_iff.mp hp
  · change b.t = (firstT t.row j).v at hx'
    change b.s = (firstT t.row (!j)).v at hy'
    cases j <;> simp only [Bool.false_eq_true,↓reduceIte,hx',hy',hu,hv,
      Bool.not_false,Bool.not_true,firstT,light,scaled_eq,PairRow.t,PairRow.s,PairRow.z,
      Int.cast_neg,Nat.cast_ofNat,true_and]
    all_goals constructor <;> congr 1 <;> ring

end Trial

structure Menu where
  a : Trial × Trial
  b : Trial × Trial
  c : Trial × Trial
  d : Trial × Trial
  e : Trial × Trial
  f : Trial × Trial

namespace Menu
variable (m : Menu)

def entry : Band → Trial × Trial
  | .b0 => m.a | .b1 => m.b | .b2 => m.c | .b3 => m.d | .b4 => m.e | .b5 => m.f
def pick (i : Band) (j : Bool) := if j then (m.entry i).1 else (m.entry i).2

def both (x y : Site) (i : Band) :=
  (m.pick i true).ok x y i true && (m.pick i false).ok x y i false

def ok (x y : Site) :=
  m.both x y .b0 && m.both x y .b1 && m.both x y .b2 &&
  m.both x y .b3 && m.both x y .b4 && m.both x y .b5

lemma valid {x y : Site} (h : m.ok x y = true) (i : Band) (j : Bool) :
    (m.pick i j).ok x y i j = true := by
  simp only [ok,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h
  have he : m.both x y i = true := by
    cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
  cases j
  · exact (Bool.and_eq_true_iff.mp he).2
  · exact (Bool.and_eq_true_iff.mp he).1

theorem sound {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
    {a : Model Ω M} {x y : Site} (hx : Within a true x) (hy : Within a false y)
    (hf : ∀ j, Fee a j 5)
    (hk : ∀ i j, (m.pick i j).costs a j) (h : m.ok x y = true) : TwoRecord a :=
  ⟨hf,fun i j => (m.pick i j).sound hx hy (hk i j) (m.valid h i j)⟩

end Menu
end Subthree.Numeric
