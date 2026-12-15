import Subthree.LevelSplit

/-! In each block the level density factors into a term independent
of the angular fraction and a scalar exponential tilt. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open _root_.Subthree.Regular.Frame Rescale

variable {m : ℕ} {w : Fin m → ℝ}
namespace Level
open Rescale.Cut
variable (L : Level w) {s : Finset (Fin m)} {i : Fin m} {y : ℝ}

def rate (x y : ℝ) := (1/x-1/y)/2
def outer (y : ℝ) (q : Info s) := exp (-(L.share q / y + L.exterior q)/2)

lemma outer_meas (y : ℝ) : Measurable (L.outer (s := s) y) :=
  (((L.share_meas.div_const y).add L.exterior_meas).neg.div_const _).exp

lemma factor (hi : i ∉ s) (hw : ∀ j ∈ s, w j = y) (hy : 0 < y) (x : Fin m → ℝ)
    (b : ℝ) (hb : L.share (info (insert i s) x) * b = w i * L.point x i) :
    L.weight x = L.outer y (info (insert i s) x) *
      exp (-(rate (w i) y * L.share (info (insert i s) x)) * b) := by
  have hs : L.share (info (insert i s) x) =
      w i * L.point x i + y * ∑ j ∈ s, L.point x j := by
    rw [← L.part_eq' hi hw,Surface.part,quadratic,Rotating.dot]
  rw [weight,outer,← Real.exp_add,exterior_eq,← Finset.sum_add_sum_compl
    (insert i s) (fun j => L.point x j),Finset.sum_insert hi]
  have hp := L.pos i
  congr 1
  rw [neg_mul,mul_assoc (rate _ _),hb,hs,rate]
  field_simp
  ring

lemma vanish {k : ℕ} (hi : i ∉ s) (hw : ∀ j ∈ s, w j = y) (hy : 0 < y)
    (hk : s.card = k+1) {f : (Fin m → ℝ) → ℝ} (hf : Measurable f)
    (g : ℝ → ℝ → ℝ) (hg : Measurable (fun p : ℝ × ℝ => g p.1 p.2))
    (he : ∀ t : ℝ, (∫ b, exp (-(rate (w i) y * t)*b) * g t b ∂Tilt.Angular.law k) = 0)
    (hc : ∀ Y t b, t = Surface.part w i s y Y → t*b = w i * Y i → f Y = g t b) :
    (∫ Y, f Y ∂L.law) = 0 := by
  let I := insert i s
  let a : I := ⟨i,Finset.mem_insert_self _ _⟩
  have hI : I.card = k+2 := by rw [show I = insert i s from rfl,Finset.card_insert_of_notMem hi,hk]
  let c := rate (w i) y
  let F := fun p : ℝ × Info I => L.outer y p.2 *
    (exp (-(c*L.share p.2)*p.1) * g (L.share p.2) p.1)
  have hm : Measurable F :=
    ((L.outer_meas y).comp measurable_snd).mul
      (((measurable_const.mul (L.share_meas.comp measurable_snd)).neg.mul measurable_fst).exp.mul
        (hg.comp ((L.share_meas.comp measurable_snd).prodMk measurable_fst)))
  have hz (q : Info I) : (∫ b, F (b,q) ∂Tilt.Angular.law k) = 0 := by
    dsimp only [F,c]
    rw [integral_const_mul,he,mul_zero]
  have heq (x) : L.weight x * f (L.point x) = F (data a x) := by
    have ha := L.portion_eq a x
    rw [L.factor hi hw hy x _ ha,hc _ _ _ (L.part_eq' hi hw x).symm ha,mul_assoc]
    rfl
  rw [L.integral hf]
  simp_rw [heq]
  rw [Cut.zero a hI F hm hz,mul_zero]

end Level
end Subthree.Regular
