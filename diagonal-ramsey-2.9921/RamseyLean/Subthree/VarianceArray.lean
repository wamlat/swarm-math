import Subthree.VariationMin

/-! Finite variance measures. Their actions on functions suffice for
the objective and for all first variations. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal


structure Range where
  L : ℝ
  W : ℝ
  C : ℝ
  low : 0 ≤ L
  cap : 0 ≤ C

abbrev Action := (ℝ → ℝ) → ℝ
abbrev ArrayV (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

def single (v c : ℝ) : Action := fun T => v*T c
def path (a b : Action) (t : ℝ) : Action := fun T => (1-t)*a T + t*b T

def act {n : ℕ} (p : ArrayV n) : Action := fun T => ∑ i, p.1 i*T (p.2 i)
def mass {n : ℕ} (p : ArrayV n) := ∑ i, p.1 i

def allowed (r : Range) (n : ℕ) : Set (ArrayV n) :=
  {p | (∀ i, 0 ≤ p.1 i) ∧ (∀ i, p.2 i ∈ Icc 0 r.C) ∧ mass p ∈ Icc r.L r.W}

variable {r : Range} {n : ℕ} {p : ArrayV n}

lemma mass_nn (h : p ∈ allowed r n) : 0 ≤ mass p := r.low.trans h.2.2.1

lemma weight_le (h : p ∈ allowed r n) (i : Fin n) : p.1 i ≤ mass p :=
  single_le_sum (fun j _ => h.1 j) (mem_univ i)

theorem compact (r : Range) (n : ℕ) : IsCompact (allowed r n) := by
  let upper : ArrayV n := (fun _ => r.W, fun _ => r.C)
  have he : allowed r n = Icc 0 upper ∩ mass ⁻¹' Icc r.L r.W := by
    ext p
    constructor
    · intro h
      exact ⟨⟨⟨h.1,fun i => (h.2.1 i).1⟩,
        ⟨fun i => (weight_le h i).trans h.2.2.2,fun i => (h.2.1 i).2⟩⟩,h.2.2⟩
    rintro ⟨⟨⟨h,k⟩,⟨_,u⟩⟩,v⟩
    exact ⟨h,fun i => ⟨k i,u i⟩,v⟩
  have hc : Continuous (mass (n := n)) := by unfold mass; fun_prop
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_Icc.preimage hc)

lemma path_zero (a b : Action) : path a b 0 = a := by ext; simp [path]

def Present (p : ArrayV n) (c : ℝ) := ∃ i, 0 < p.1 i ∧ p.2 i = c

lemma present_range {c : ℝ} (h : p ∈ allowed r n) (hc : Present p c) : c ∈ Icc 0 r.C := by
  obtain ⟨i,_,rfl⟩ := hc
  exact h.2.1 i

lemma act_congr (h : p ∈ allowed r n) {f g : ℝ → ℝ}
    (he : ∀ c, Present p c → f c = g c) : act p f = act p g := by
  apply sum_congr rfl
  intro i _
  rcases (h.1 i).eq_or_lt with e|e
  · rw [← e,zero_mul,zero_mul]
  rw [he _ ⟨i,e,rfl⟩]

lemma act_const (p : ArrayV n) (a : ℝ) : act p (fun _ => a) = mass p * a := by
  rw [act,mass,sum_mul]

end Subthree.Marginal.Extreme
