import Subthree.RestrictedAction

/-! Exchanging the lists and the selected color preserves the entire merged coefficient table. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

variable {D : Finset A} {i j : A} {k : Bool}

variable [Fintype A]

def merge (D : Finset A) (i : A) (k : Bool) (β γ : Finset A → ℝ) :=
  mask (colored D i k) (β-γ) + γ

lemma merge_swap (h₀ : β ∅ = γ ∅) (h₁ : β univ = γ univ)
    (D : Finset A) (i : A) (k : Bool) :
    merge D i k β γ = merge D i (!k) γ β := by
  funext B
  by_cases he : B = ∅
  · subst B
    simp [merge,mask,h₀]
  by_cases hu : B = univ
  · subst B
    simp [merge,mask,h₁]
  have hn := nonempty_iff_ne_empty.mpr he
  simp only [merge,Pi.add_apply,mask,mem_colored,hn,ne_eq,hu,not_false_eq_true,and_self,
    true_and,Pi.sub_apply]
  cases k <;> cases color D i B <;> simp

def exchange (D : Finset A) (i : A) (k : Bool) (β γ : Finset A → ℝ) :=
  ∑ R ∈ packs D i k, (∏ B ∈ R, (β B-γ B)) * series γ (covered R)ᶜ

lemma merge_expansion (D : Finset A) (i : A) (k : Bool) (β γ : Finset A → ℝ) :
    series (merge D i k β γ) univ = series γ univ + exchange D i k β γ := by
  rw [merge,series_mask,restrict_packs]
  rfl

lemma exchange_eq (h₀ : β ∅ = γ ∅) (h₁ : β univ = γ univ)
    (D : Finset A) (i : A) (k : Bool) :
    series γ univ + exchange D i k β γ =
      series β univ + exchange D i (!k) γ β := by
  rw [← merge_expansion,← merge_expansion,merge_swap h₀ h₁]

end Slots

end Subthree.Frob
