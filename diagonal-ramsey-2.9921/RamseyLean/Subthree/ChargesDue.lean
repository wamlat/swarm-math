import Subthree.Tariff

/-! Compare the requests arising from a certificate with the grid,
including both orientations in every variance band. The outer cases
keep their exact unrounded test parameter. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Filter Finset Numeric

open Marginal
namespace Tariff
variable (T : Tariff)

def sides (z : Joint) (s : Grid.Span) (i : Band) (j : Bool) :=
  let c := (z.tests.pick i j).duo j
  test T (z.right s).p c.x.b.r c.x.K && test T (z.left s).p c.y.b.r c.y.K

def both (z : Joint) (s : Grid.Span) (i : Band) :=
  sides T z s i true && sides T z s i false

def joint (z : Joint) (s : Grid.Span) :=
  test T (z.left s).p smallTest (readQ z.red 4*smallTest*smallTest) &&
  test T (z.right s).p smallTest (readQ z.blue 4*smallTest*smallTest) &&
  both T z s .b0 && both T z s .b1 && both T z s .b2 &&
  both T z s .b3 && both T z s .b4 && both T z s .b5

lemma joint_ok {z : Joint} {s : Grid.Span} (ht : Valid T)
    (h : joint T z s = true) : z.needs s cost := by
  simp only [joint,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h
  refine ⟨request T ht ha, request T ht hb,?_⟩
  intro i j
  have hi : both T z s i = true := by
    cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
  have hj : sides T z s i j = true := by
    cases j
    · exact (Bool.and_eq_true_iff.mp hi).2
    · exact (Bool.and_eq_true_iff.mp hi).1
  exact ⟨request T ht (Bool.and_eq_true_iff.mp hj).1,
    request T ht (Bool.and_eq_true_iff.mp hj).2⟩

def grid : List Grid.Span → List Joint → Bool
  | [],[] => true
  | s::ss,z::zs => joint T z s && grid ss zs
  | _,_ => false

lemma grid_ok {ss : List Grid.Span} {zs : List Joint} (ht : Valid T)
    (h : grid T ss zs = true) : needsJoints cost ss zs := by
  induction ss generalizing zs with
  | nil => cases zs <;> simp_all only [grid,needsJoints,Bool.false_eq_true]
  | cons a ss ih =>
    cases zs with
    | nil => simp [grid] at h
    | cons z zs =>
      simp only [grid,Bool.and_eq_true] at h
      exact ⟨joint_ok T ht h.1,ih h.2⟩

def outer (w : OuterData) (o : Grid.Outer) : Point :=
  ⟨(w.site o).p,w.method.t,w.alt.K⟩

def extras (e : Entry) : List Point :=
  outer e.witness.first e.block.red ::
  match e.block.lane,e.witness.other with
  | .high b _, some w => [outer w b]
  | _,_ => []

def check (e : Entry) :=
  (extras e).all Point.ok && grid T (spans e.block) e.witness.inner

lemma sound {e : Entry} (ht : Valid T) (h : check T e = true)
    (ho : ∀ p ∈ extras e, p.Paid) : e.needs cost := by
  have he := (Bool.and_eq_true_iff.mp e.checked).2
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
  have hh : ∀ p ∈ extras e, Request cost p.p p.t p.k :=
    fun p hp => p.pay (List.all_eq_true.mp ha p hp) (ho p hp)
  refine ⟨hh _ (List.mem_cons_self ..),grid_ok T ht hb,?_⟩
  unfold extras at hh
  cases hu : e.block.lane <;> cases hv : e.witness.other <;>
    simp only [hu,hv,Bool.false_eq_true] at he hh
  · trivial
  · exact hh _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

end Tariff
end Subthree.Regular
