import Subthree.OpBound
import Subthree.Sequence

/-! Uniform bounds along every sequence of counterexample states. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Variation Tails
open Overlaps.Cert (Seed)

lemma escort_control {V : Type} [Fintype V] [DecidableEq V]
    {u δ ξ : ℝ} (a : Seed V) (hu : 0 < u) (hd : 0 < δ) (hs : δ ≤ u) (hx : 0 < ξ)
    (bound : ∀ E : Finset V, 0 < massOn (a.1.escort (1+ξ)) E →
      u*log (massOn (a.1.escort (1+ξ)) E) ≤ δ*(log E.card-log (Scale.support a).card)) :
    Tails.Control (a.1.escort (1+ξ)) (Scale.support a) u δ := by
  refine ⟨hu,hd,hs,?_,?_,bound⟩
  · exact fun i hi => ac a.1 hx (Scale.carried a i hi)
  · intro i hi
    exact div_pos (Real.rpow_pos_of_pos
      (lt_of_le_of_ne (a.1.nonneg i) (Ne.symm (Finset.mem_filter.mp hi).2)) _)
      (a.1.powerSum_pos _)

variable {s : Setting} {P : Plan s}

lemma State.restrict_bound (x : State P) {f : x.V → ℝ} (hn : ∀ i, 0 ≤ f i)
    {t : ℝ} (h : x.witness.top.μ.mean f ≤ t) :
    x.law.mean (fun i => f i.val) ≤ 2*t := by
  have hv : 0 ≤ x.law.mean (fun i => f i.val) := x.law.mean_nonneg (fun i => hn _)
  have he : x.witness.top.μ.kept x.retained * x.law.mean (fun i => f i.val) ≤ t :=
    (x.witness.top.μ.restrict_mean x.retained _ _ hn).trans h
  linarith only [he,mul_le_mul_of_nonneg_right x.half hv]

lemma opCost_anti {u δ c β : ℝ} (hu : 0 < u) (hc : 0 < c) (hβ : c ≤ β) :
    opCost u δ β ≤ opCost u δ c := by
  unfold opCost
  have hi := one_div_le_one_div_of_le hc hβ
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hi) (by positivity))

namespace Run
variable (R : Run P)

lemma late {u : ℝ} (hu : 0 < u) : ∀ᶠ i : ℕ in atTop,
    2*(u/(R.x i).K.n) ≤ b u R.δ := by
  have hb : 0 < b u R.δ := div_pos R.hd (by positivity)
  have hlim := (tendsto_natCast_atTop_atTop (R := ℝ)).comp R.grows
  filter_upwards [hlim.eventually (eventually_ge_atTop ((2*u/b u R.δ+1)/R.γ))] with i hi
  have hp : 0 < ((R.x i).K.n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (R.x i).K.hn
  rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm (b _ _),← div_le_iff₀ hb,R.power]
  have he : 2*u/b u R.δ+1 ≤ (R.x i).N * R.γ := (div_le_iff₀ R.hg).mp hi
  linarith only [he,Nat.lt_floor_add_one (R.γ*((R.x i).N:ℝ))]

theorem red_operator : ∀ᶠ i : ℕ in atTop, ∀ g : (R.x i).V → ℝ,
    (R.x i).law.mean (fun j => (applyL (R.x i).red (R.x i).K.n g j.val)^2) ≤
      2*opCost (1/s.w) R.δ R.c * (R.x i).a.1.mean (fun y => (g y)^2) := by
  have hu := one_div_pos.mpr s.hw
  filter_upwards [R.late hu] with i hi
  intro g
  let x := R.x i
  have hd : x.K.δ = R.δ := R.loss i
  have h := escort_control x.a hu x.K.hd (hd.trans_le R.redLoss.le) x.K.xp
    x.witness.top.red_support
  rw [hd] at h
  have hc : R.c ≤ x.a.2.val := (R.shifts i).symm.trans_le x.witness.left
  have hv := op_bound (x.witness.top.red_stat (Nat.zero_lt_of_lt x.K.hn))
    x.K.hn x.witness.top.pos x.K.xp x.K.red_exp h x.K.rx hi g
  rw [mul_assoc]
  exact x.restrict_bound (fun j => sq_nonneg _) (hv.trans
    (mul_le_mul_of_nonneg_right (opCost_anti hu R.hc hc)
      (x.a.1.mean_nonneg fun y => sq_nonneg _)))

theorem blue_operator (ha : 0 < s.u) : ∀ᶠ i : ℕ in atTop, ∀ g : (R.x i).V → ℝ,
    (R.x i).law.mean (fun j => (applyL (R.x i).blue (R.x i).K.n g j.val)^2) ≤
      2*opCost (s.u/s.w) R.δ R.c * (R.x i).b.1.mean (fun y => (g y)^2) := by
  have hu := div_pos ha s.hw
  filter_upwards [R.late hu] with i hi
  intro g
  let x := R.x i
  have hd : x.K.δ = R.δ := R.loss i
  have h := escort_control x.b hu x.K.hd (hd.trans_le (R.blueLoss ha).le) x.K.yp
    (x.witness.top.blue_support ha)
  rw [hd] at h
  have hc : R.c ≤ x.b.2.val := (R.shifts i).symm.trans_le x.witness.right
  have hv := op_bound (x.witness.top.blue_stat (Nat.zero_lt_of_lt x.K.hn))
    x.K.hn x.witness.top.pos x.K.yp (x.K.blue_exp ha) h x.K.by_eq hi g
  rw [mul_assoc]
  exact x.restrict_bound (fun j => sq_nonneg _) (hv.trans
    (mul_le_mul_of_nonneg_right (opCost_anti hu R.hc hc)
      (x.b.1.mean_nonneg fun y => sq_nonneg _)))

end Run
end Subthree
