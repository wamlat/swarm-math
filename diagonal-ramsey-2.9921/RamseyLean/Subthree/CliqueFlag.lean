import Subthree.CliqueDensity

/-! An ordered clique indicator splits into the tail indicator and all required edges to the first pivot. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace ES
variable {V : Type} [Fintype V] [DecidableEq V]
  {C : Colour V} {W Q S Y Z : Finset V} {μ : Weights V}
  {N k : ℕ} {j : Bool} {p a b c d t δ ε : ℝ}

open Frob Observe
open scoped Classical
variable {σ ρ : Weights V} {v : Fin k → V}

def flag (C : Colour V) (j : Bool) (v : Fin k → V) : ℝ :=
  if OrderedClique C j v then 1 else 0

def edge (C : Colour V) (j : Bool) (x y : V) : ℝ := if C.Adj j x y then 1 else 0

def frequency (C : Colour V) (j : Bool) (μ : Weights V) (k : ℕ) :=
  (draws k μ).mean (flag C j)

omit [Fintype V] [DecidableEq V] in
lemma flag_mem (C : Colour V) (j : Bool) (v : Fin k → V) :
    0 ≤ flag C j v ∧ flag C j v ≤ 1 := by
  unfold flag
  split <;> simp

omit [Fintype V] in
lemma edge_mem (C : Colour V) (j : Bool) (x y : V) :
    0 ≤ edge C j x y ∧ edge C j x y ≤ 1 := by
  unfold edge
  split <;> simp

omit [Fintype V] [DecidableEq V] in
lemma ordered_cons (C : Colour V) (j : Bool) (x : V) (v : Fin k → V) :
    OrderedClique C j (Observe.cons x v) ↔ OrderedClique C j v ∧ ∀ l, C.Adj j (v l) x := by
  constructor
  · intro h
    constructor
    · simpa only [Observe.cons,Fin.cons_succ] using h.tail
    intro l
    simpa only [Observe.cons,Fin.cons_succ,Fin.cons_zero] using h l.succ 0 (Fin.succ_ne_zero l)
  rintro ⟨hv,he⟩ a b
  cases a using Fin.cases <;> cases b using Fin.cases
  · exact fun hn => (hn rfl).elim
  · next i => intro _; simpa [Observe.cons] using (C.comm _ _ _).mp (he i)
  · next i => intro _; simpa [Observe.cons] using he i
  · next i l =>
    intro h
    simpa [Observe.cons] using hv i l (fun hh => h (congrArg Fin.succ hh))

end ES

end Subthree
