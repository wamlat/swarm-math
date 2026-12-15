import Subthree.VarianceMinimum

/-! The two cases in the independent-law estimates. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal


def two (a b c : ℝ) : Action := fun f => a*f 0 + b*f c

def Segment (r : Range) (a b c : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ c ∈ Icc 0 r.C ∧ ((a = 0 ∧ b ∈ Icc r.L r.W) ∨ a+b = r.L)

def Reduced (r : Range) (A : Action) : Prop := ∃ a b c, Segment r a b c ∧ A = two a b c

variable {r : Range} {n : ℕ} {p : ArrayV n} {c : ℝ} {T : ℝ → ℝ}

lemma reduced_single (h : p ∈ allowed r n) (hc : c ∈ Icc 0 r.C)
    (hall : ∀ x, Present p x → x = c) : Reduced r (act p) := by
  refine ⟨0,mass p,c,⟨le_rfl,mass_nn h,hc,Or.inl ⟨rfl,h.2.2⟩⟩,?_⟩
  ext f
  rw [two,zero_mul,zero_add,← act_const]
  exact act_congr h (fun x hx => congrArg f (hall x hx))

def weight₀ (p : ArrayV n) := ∑ i, if p.2 i = 0 then p.1 i else 0
def weight₁ (p : ArrayV n) := ∑ i, if p.2 i = 0 then 0 else p.1 i

lemma add_weights (p : ArrayV n) : weight₀ p + weight₁ p = mass p := by
  rw [weight₀,weight₁,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp

lemma reduced_pair (h : p ∈ allowed r n) (hc : c ∈ Icc 0 r.C)
    (hall : ∀ x, Present p x → 0 < x → x = c) (he : mass p = r.L) :
    Reduced r (act p) := by
  have h₀ : 0 ≤ weight₀ p := sum_nonneg fun i _ => ite_nonneg (h.1 i) le_rfl
  have h₁ : 0 ≤ weight₁ p := sum_nonneg fun i _ => ite_nonneg le_rfl (h.1 i)
  refine ⟨_,_,c,⟨h₀,h₁,hc,Or.inr ((add_weights _).trans he)⟩,?_⟩
  ext f
  rw [two,weight₀,weight₁,sum_mul,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : p.2 i = 0
  · simp [hi]
  rcases (h.1 i).eq_or_lt with hk|hk
  · simp [← hk]
  have hh := hall _ ⟨i,hk,rfl⟩ (lt_of_le_of_ne (h.2.1 i).1 (Ne.symm hi))
  rw [ite_eq_right hi,ite_eq_right hi,zero_mul,zero_add,hh]

theorem Stationary.reduced (hs : Stationary r p T) (h : p ∈ allowed r n) (s : Shape T r.C)
    (hn : 4 ≤ n) : Reduced r (act p) := by
  by_cases hp : ∃ c, Present p c ∧ 0 < c
  · obtain ⟨c,hc,hc'⟩ := hp
    have hh := present_range h hc
    have hm := hs.minimum h s hn hc
    have hu (x) (hx : Present p x) (hx' : 0 < x) : x = c :=
      s.unique hx' (present_range h hx).2 hc' hh.2 (hs.minimum h s hn hx) hm
    by_cases hz : Present p 0
    · have ht := s.tied hc' hh.2 (hs.minimum h s hn hz) hm
      have hl := hs 0 (present_range h hz) (hs.free h s hn (present_range h hz))
        r.L ⟨le_rfl,h.2.2.1.trans h.2.2.2⟩
      rw [← hs.equal h hz] at hl
      exact reduced_pair h hh hu (le_antisymm ((mul_le_mul_iff_left₀ ht).mp hl) h.2.2.1)
    exact reduced_single h hh (fun x hx => hu x hx (lt_of_le_of_ne (present_range h hx).1
      (fun he => hz (he.symm ▸ hx))))
  refine reduced_single h ⟨le_rfl,r.cap⟩ ?_
  intro x hx
  exact le_antisymm (not_lt.mp (fun hg => hp ⟨x,hx,hg⟩)) (present_range h hx).1

end Subthree.Marginal.Extreme
