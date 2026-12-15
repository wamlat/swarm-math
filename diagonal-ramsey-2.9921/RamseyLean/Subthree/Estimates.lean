import Subthree.Exponential

/-! For every counterexample sequence, the retained laws satisfy (4.2)
and (4.3) for each active colour with uniform, explicit constants.
Apply Restricted.row_exp, Restricted.col_exp or Restricted.product. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Ent
variable {s : Setting} {P : Plan s} (R : Run P)

lemma tolerance_le {n : ℕ} (hn : 100 ≤ n) : tolerance n ≤ 1 := by
  have ht : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hh : 1 ≤ √(n:ℝ) := (Real.le_sqrt zero_le_one (by positivity)).mpr (by rw [one_pow]; exact ht)
  have hp : 0 < √(n:ℝ) := zero_lt_one.trans_le hh
  exact (Real.sqrt_le_left zero_le_one).mpr (by rw [one_pow,div_le_iff₀ hp,one_mul];exact hh)

theorem red_estimates : ∀ᶠ i : ℕ in atTop,
    Restricted (R.x i).law (R.x i).a.1
      (fun j => Matrix.L (R.x i).red (R.x i).K.n j.val) (1/s.w) R.δ R.c := by
  have hu := one_div_pos.mpr s.hw
  filter_upwards [R.late hu] with i hi
  let x := R.x i
  have hd : x.K.δ = R.δ := R.loss i
  have h := escort_control x.a hu x.K.hd (hd.trans_le R.redLoss.le) x.K.xp
    (x.witness.top.red_support)
  rw [hd] at h
  have hc : R.c ≤ x.red.β := (R.shifts i).symm.trans_le x.witness.left
  apply Ent.restrict hu R.hd R.hc hc x.half
  · intro j
    exact ⟨j.property.1,j.property.2.1.trans (tolerance_le x.big)⟩
  intro ρ hr
  exact ⟨_,Ent.build (x.witness.top.red_stat (Nat.zero_lt_of_lt x.K.hn))
    x.K.hn x.witness.top.pos x.K.xp (x.K.red_exp) h x.K.rx hi hr⟩

theorem blue_estimates (ha : 0 < s.u) : ∀ᶠ i : ℕ in atTop,
    Restricted (R.x i).law (R.x i).b.1
      (fun j => Matrix.L (R.x i).blue (R.x i).K.n j.val) (s.u/s.w) R.δ R.c := by
  have hu := div_pos ha s.hw
  filter_upwards [R.late hu] with i hi
  let x := R.x i
  have hd : x.K.δ = R.δ := R.loss i
  have h := escort_control x.b hu x.K.hd (hd.trans_le (R.blueLoss ha).le) x.K.yp
    (x.witness.top.blue_support ha)
  rw [hd] at h
  have hc : R.c ≤ x.blue.β := (R.shifts i).symm.trans_le x.witness.right
  apply Ent.restrict hu R.hd R.hc hc x.half
  · intro j
    exact ⟨j.property.1,j.property.2.2.trans (tolerance_le x.big)⟩
  intro ρ hr
  exact ⟨_,Ent.build (x.witness.top.blue_stat (Nat.zero_lt_of_lt x.K.hn))
    x.K.hn x.witness.top.pos x.K.yp (x.K.blue_exp ha) h x.K.by_eq hi hr⟩

end Subthree.Run
