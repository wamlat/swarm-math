import Subthree.RunRestricted

/-! Restriction is a valid factor with the identity row map. Its entropy converges along every selection. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor

variable (j : Bool)

def restrictedFactor : R.Factor j where
  g := R.restricted j
  D := fun _ => 1
  nn := .of_forall fun _ _ _ => R.restricted_nn j _ _ _
  powers := Powers.uniform (B := 1/R.c) (.of_forall fun _ => R.restricted_bound j _) _ _
  contraction := .of_forall fun _ _ _ X => by simp
  mixed := by
    apply Invisible.of_norm
    have he := R.error_zero.mono_left Nat.hyperfilter_le_atTop
    have ht := (he.const_mul (1/R.c)).add he
    rw [mul_zero,zero_add] at ht
    apply squeeze_zero (fun _ => norm_nonneg _) _ ht
    intro i
    rw [Matrix.one_mul,code,code,← encode_sub]
    exact encode_length _ _ (add_nonneg (mul_nonneg (one_div_pos.mpr R.hc).le
      (R.error_nn i)) (R.error_nn i)) (R.restricted_error j i)

theorem mass_limit (v : ∀ i, R.Row i) :
    Tendsto (fun i => R.blockMass j i (v i)) U (𝓝 (R.limitingDen j)) := by
  have he := R.error_zero.mono_left Nat.hyperfilter_le_atTop
  have ha := (R.den_limit j).sub he
  have hb := (R.den_limit j).add he
  rw [sub_zero] at ha
  rw [add_zero] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le ha hb
  · intro i
    linarith only [(abs_le.mp (R.mass_close j i (v i))).1]
  intro i
  linarith only [(abs_le.mp (R.mass_close j i (v i))).2]

theorem restricted_cost_limit (v : ∀ i, R.Row i) :
    Tendsto (fun i => rowCost (R.columnWeights j i) (R.restrictedFactor j |>.g i (v i)))
      U (𝓝 (-log (R.limitingDen j))) := by
  simp only [restrictedFactor,R.restricted_entropy]
  exact ((R.mass_limit j v).log (R.limitingDen_pos j).ne').neg

end Subthree.Run
