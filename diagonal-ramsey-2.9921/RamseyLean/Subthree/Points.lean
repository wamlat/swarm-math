import Reduction

/-! Enumerate points by position. Two equal marks in a window can
have different positions, and a tuple never uses one position twice. -/
noncomputable section
namespace Subthree.Poisson
open Ramsey Real Finset
open scoped ENNReal

structure Points (M : Type) where
  n : ℕ
  y : Fin n → M

variable {M : Type} (p : Points M)

namespace Points
def grow (f : M → ℝ) := ∏ i, (1 + f (p.y i))
def total (f : M → ℝ) := ∑ i, f (p.y i)

abbrev groups (k : ℕ) := powersetCard k (univ : Finset (Fin p.n))

def order {k : ℕ} (s : ↥(p.groups k)) : Fin k ≃ ↥s.val :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,
    (mem_powersetCard.mp s.property).2])

abbrev slots (k : ℕ) := ↥(p.groups k) × Equiv.Perm (Fin k)

def marks (k : ℕ) (a : p.slots k) (i : Fin k) := p.y (p.order a.1 (a.2 i))

def tuples (k : ℕ) : List (Fin k → M) :=
  List.ofFn (fun i => p.marks k ((Fintype.equivFin (p.slots k)).symm i))

lemma enumerate (k : ℕ) (H : (Fin k → M) → ℝ≥0∞) :
    ((p.tuples k).map H).sum = ∑ a : p.slots k, H (p.marks k a) := by
  rw [tuples,List.map_ofFn,List.sum_ofFn]
  exact (Fintype.equivFin (p.slots k)).symm.sum_comp (fun a => H (p.marks k a))

lemma along (k : ℕ) (f : M → ℝ) (a : p.slots k) :
    (∏ i, f (p.marks k a i)) = ∏ i ∈ a.1.val, f (p.y i) := by
  let e := a.2.trans (p.order a.1)
  have he := e.prod_comp (fun i => f (p.y i.val))
  exact he.trans (prod_attach a.1.val (fun i => f (p.y i)))

lemma coeff (k : ℕ) (f : M → ℝ) :
    (∑ a : p.slots k, ∏ i, f (p.marks k a i)) / k.factorial =
      ∑ s ∈ p.groups k, ∏ i ∈ s, f (p.y i) := by
  simp_rw [p.along]
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_sum,mul_div_cancel_left₀ _ (by positivity : (k.factorial:ℝ) ≠ 0)]
  exact sum_attach (p.groups k) (fun s => ∏ i ∈ s, f (p.y i))

lemma series (f : M → ℝ) :
    p.grow f = ∑ k ∈ range (p.n+1),
      (∑ a : p.slots k, ∏ i, f (p.marks k a i))/k.factorial := by
  simp_rw [p.coeff]
  rw [grow,prod_one_add,sum_powerset,card_univ,Fintype.card_fin]

lemma grow_mono {f g : M → ℝ} (hf : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) :
    p.grow f ≤ p.grow g :=
  prod_le_prod₀ (fun _ _ => add_nonneg zero_le_one (hf _)) (fun _ _ => add_le_add le_rfl (h _))

lemma grow_pos {f : M → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 < p.grow f :=
  prod_pos (fun _ _ => add_pos_of_pos_of_nonneg one_pos (hf _))

end Points

def term {k : ℕ} (g : M → ℝ) (x : Fin k → M) := ∏ i, g (x i)
def diff {k : ℕ} (f g : M → ℝ) (c : ℝ) (x : Fin k → M) := term g x - c * term f x

structure Increase (f g : M → ℝ) (c : ℝ) : Prop where
  nn : ∀ x, 0 ≤ f x
  le : ∀ x, f x ≤ g x
  lo : 0 ≤ c
  hi : c ≤ 1

namespace Increase
variable {f g : M → ℝ} {c : ℝ} (h : Increase f g c)
include h
lemma gn (x : M) : 0 ≤ g x := (h.nn x).trans (h.le x)
lemma positive {k : ℕ} (x : Fin k → M) : 0 ≤ diff f g c x := by
  apply sub_nonneg.mpr
  have hv : 0 ≤ term f x := prod_nonneg (fun _ _ => h.nn _)
  exact (mul_le_of_le_one_left hv h.hi).trans
    (prod_le_prod₀ (fun _ _ => h.nn _) (fun _ _ => h.le _))
lemma inc : 0 ≤ p.grow g - c*p.grow f := by
  exact sub_nonneg.mpr ((mul_le_of_le_one_left (p.grow_pos h.nn).le h.hi).trans
    (p.grow_mono h.nn h.le))

lemma expand :
    ENNReal.ofReal (p.grow g - c*p.grow f) ≤
    ∑' k : ℕ, ENNReal.ofReal (1/(k.factorial:ℝ)) *
      ((p.tuples k).map (fun x => ENNReal.ofReal (diff f g c x))).sum := by
  rw [ENNReal.tsum_eq_iSup_nat]
  apply le_iSup_of_le (p.n+1)
  have he : p.grow g - c*p.grow f =
      ∑ k ∈ range (p.n+1), (1/(k.factorial:ℝ)) *
        ∑ a : p.slots k, diff f g c (p.marks k a) := by
    rw [p.series,p.series, mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    unfold diff term
    rw [sum_sub_distrib,← mul_sum]
    ring
  rw [he,ENNReal.ofReal_sum_of_nonneg (by
    intro k _; exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => h.positive _))]
  apply le_of_eq
  apply sum_congr rfl
  intro k _
  rw [ENNReal.ofReal_mul (by positivity),p.enumerate,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => h.positive _)]

end Increase
end Subthree.Poisson

