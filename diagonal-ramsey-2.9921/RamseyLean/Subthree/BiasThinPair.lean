import Subthree.BiasThin

/-! Apply the vanishing cumulants to a single count variable and one centred Gaussian projection. -/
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
variable {H : J → Ω → ℝ} [DecidableEq A]
variable {σ : J → Bool} {c : Bool → B → ℝ} {j : B → J}

theorem thin_pair (h : Thin ν (couple N Z) id) :
    Mixed (moments ν N Z) (joint ν N Z) := by
  apply mixed h.toMomentLaw
  intro i k hk
  exact h.higher (tags (i+1) k) (by simpa only [Function.id_comp,mult_false] using hk)

theorem thin_independent {v : ℝ} [IsProbabilityMeasure ν] (h : Thin ν (couple N Z) id)
    (hp : PairLaw ν N Z v) : IndepFun N Z ν :=
  hp.independent (thin_pair h)

def kind : K ⊕ J → Bool := Sum.elim (fun _ => true) (fun _ => false)

def together (D : K → Ω → ℕ) (H : J → Ω → ℝ) : K ⊕ J → Ω → ℝ :=
  Sum.elim (fun i ω => (D i ω:ℝ)) H

def mask (u : K → ℝ) (v : J → ℝ) (l : Bool) (i : K ⊕ J) :=
  if kind i = l then Sum.elim u v i else 0

lemma mask_respects {K' J' : Type} (u : K → ℝ) (v : J → ℝ) (x : K → K') (y : J → J') :
    Respects kind (mask u v) (Sum.map x y) := by
  intro l i h
  have ht : kind i = l := by
    by_contra he
    exact h (ite_eq_right he)
  cases i <;> exact ht

end Subthree.Frob.Loeb.Bias
