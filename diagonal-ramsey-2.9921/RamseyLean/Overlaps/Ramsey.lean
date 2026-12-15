module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Overlaps.Cardinality

/-! The uniform bound for the classical two-colour Ramsey number.
We use mathlib's clique and independent-set predicates, with exact sizes. -/

@[expose] public section
noncomputable section
namespace Overlaps
open Real Finset
open scoped Classical

/-- Every graph on n vertices contains a k-clique or an independent set of size l. -/
def Forces (k l n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), (∃ X, G.IsNClique k X) ∨ (∃ X, G.IsNIndepSet l X)

namespace Colour
variable {V : Type} {k l : ℕ}

def toGraph (C : Colour V) : SimpleGraph V where
  Adj := C.Adj true
  symm := ⟨fun i j => (C.comm true i j).mp⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def ofGraph (G : SimpleGraph V) : Colour V where
  edge i j := decide (G.Adj i j)
  symm i j := by simp only [G.adj_comm (u := i) (v := j)]

lemma avoid_iff [Fintype V] (C : Colour V) (t : Bool) :
    C.Avoid t univ k ↔ ¬ ∃ X, X.card = k ∧ C.Mono t X := by
  constructor
  · rintro h ⟨X,hx,hm⟩
    exact (h X (subset_univ X) hm).ne hx
  intro h X _ hm
  by_contra! hh
  obtain ⟨Y,hy,he⟩ := exists_subset_card_eq hh
  exact h ⟨Y,he,fun i hi j hj hij => hm i (hy hi) j (hy hj) hij⟩

end Colour

variable {k l n : ℕ}

/-- Avoiding the two colours on every subset is precisely the obstruction to forcing. -/
theorem forces_iff : Forces k l n ↔ ∀ C : Colour (Fin n), ¬ C.Bad univ k l := by
  constructor
  · intro h C hb
    rcases h C.toGraph with ⟨X,hx⟩|⟨X,hx⟩
    · exact (hb.1 X (subset_univ X) fun i hi j hj hij =>
        (hx.isClique hi hj hij).2).ne hx.card_eq
    · apply (hb.2 X (subset_univ X) _).ne hx.card_eq
      intro i hi j hj hij
      exact Bool.eq_false_iff.mpr (fun he => hx.isIndepSet hi hj hij ⟨hij,he⟩)
  intro h G
  by_contra! hn
  apply h (Colour.ofGraph G)
  rw [Colour.Bad,Colour.avoid_iff,Colour.avoid_iff]
  constructor
  · rintro ⟨X,hx,hm⟩
    apply hn.1 X
    refine ⟨?_,hx⟩
    intro i hi j hj hij
    simpa [Colour.ofGraph] using hm i hi j hj hij
  · rintro ⟨X,hx,hm⟩
    apply hn.2 X
    refine ⟨?_,hx⟩
    intro i hi j hj hij
    simpa [Colour.ofGraph] using hm i hi j hj hij

/-- Finiteness follows from the elementary weighted Ramsey recurrence. -/
theorem forces_exists (k l : ℕ) : ∃ n, Forces k l n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (exp (-(k:ℝ)*log (1/2) - (l:ℝ)*log (1-1/2)))
  refine ⟨n,forces_iff.mpr ?_⟩
  intro C h
  have he := Colour.elementary (p := 1/2) (by norm_num) (by norm_num) h
  rw [card_univ,Fintype.card_fin] at he
  linarith only [he,hn]

/-- The least n such that every simple graph on Fin n contains a k-clique
or an independent set of size l. -/
def ramseyNumber (k l : ℕ) : ℕ := Nat.find (forces_exists k l)

theorem ramsey_forces (k l : ℕ) : Forces k l (ramseyNumber k l) :=
  Nat.find_spec (forces_exists k l)

theorem ramsey_le (h : Forces k l n) : ramseyNumber k l ≤ n :=
  Nat.find_min' (forces_exists k l) h

/-- Theorem of the paper. One threshold works for all positive k and l. -/
theorem eventual_ramsey :
    ∃ N : ℕ, ∀ k l : ℕ, 0 < k → 0 < l → N ≤ k+l →
      (ramseyNumber k l : ℝ) < exp (1.14254 * √((k:ℝ)*l)) ∧
      exp (1.14254 * √((k:ℝ)*l)) < (3.135:ℝ) ^ √((k:ℝ)*l) := by
  obtain ⟨N,hN⟩ := Cert.eventual_card
  refine ⟨N,?_⟩
  intro k l hk hl hn
  refine ⟨?_, Bounds.change_base (by positivity)⟩
  rcases Nat.eq_zero_or_pos (ramseyNumber k l) with he|hr
  · rw [he,Nat.cast_zero]
    exact exp_pos _
  have nf : ¬ Forces k l (ramseyNumber k l - 1) := fun h => by
    have := ramsey_le h
    omega
  rw [forces_iff] at nf
  push Not at nf
  obtain ⟨C,hC⟩ := nf
  have he := hN k l hn C univ hC
  rw [card_univ,Fintype.card_fin,Nat.cast_sub hr,Nat.cast_one,sub_add_cancel] at he
  exact he

theorem diagonal :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (ramseyNumber k k : ℝ) < (3.135:ℝ)^k := by
  obtain ⟨N,hN⟩ := eventual_ramsey
  refine ⟨max N 1,?_⟩
  intro k hk
  obtain ⟨ha,hb⟩ := hN k k (by omega) (by omega) (by omega)
  have he := ha.trans hb
  rwa [Real.sqrt_mul_self (Nat.cast_nonneg k),Real.rpow_natCast] at he

theorem off_diagonal :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ramseyNumber k ⌊0.924*(k:ℝ)⌋₊ < 3^k := by
  obtain ⟨N,hN⟩ := eventual_ramsey
  refine ⟨max N 2,?_⟩
  intro k hk
  have hk' : 0 < k := by omega
  have hl : 0 < ⌊0.924*(k:ℝ)⌋₊ := by
    apply Nat.floor_pos.mpr
    have : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    linarith
  have he := (hN k _ hk' hl (by omega)).1.trans (Bounds.floor_bound hk')
  exact_mod_cast he

end Overlaps
