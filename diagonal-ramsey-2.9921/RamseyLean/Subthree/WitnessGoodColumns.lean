import Subthree.WitnessGoodRows

/-! Read the same uniform estimate under the factorization law of each column and translate it to the original centered coordinates. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def blockBias (i : ℕ) (l : Bool) (r : Round R i) (v : Path R i) (y : R.Col i) :=
  Sampling.block (slots R i) r v (fun x => R.bias d.j d.t l i x y)

def GoodColumn (i : ℕ) (l : Bool) (v : Path R i) (y : R.Col i) :=
  ∀ r, |d.blockBias i l r v y - d.base i l y| ≤ eps (R.pwr i)^2

lemma good_iff (i : ℕ) (l : Bool) (v : Path R i) (y : R.Col i) :
    d.GoodColumn i l v y ↔
      ∀ r, |Sampling.block (slots R i) r v (fun x => d.H i l x y) -
        Features.expect (d.ρ i) (d.H i l) y| ≤ eps (R.pwr i)^2 := by
  simp only [GoodColumn,blockBias,base,Sampling.block,H,columnFactor,Features.expect,
    Weights.mean_add,Weights.mean_const,add_sub_add_left_eq_sub]

theorem good_columns (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      risk law (d.γ i l) (fun v y => ¬d.GoodColumn i l v y) ≤ eps (R.pwr i)^30 := by
  have hb := one_div_pos.mpr R.hc
  have hs := risk_scale hb zero_lt_one
  filter_upwards [d.ready,R.pwr_limit.eventually hs] with i hi h law hl
  have hn := Nat.cast_pos.mp (R.pwr_pos i)
  simp_rw [d.good_iff]
  refine le_trans ?_ h
  apply all_blocks (k := rounds (R.pwr i)) (X := fun y x => d.H i l x y)
    (z := Features.expect (d.ρ i) (d.H i l)) hl.process (blockSize_pos hn) (eps_pos hn) hb
  · exact fun y v => (abs_of_nonneg (d.H_range i l v y).1).trans_le (d.H_range i l v y).2
  intro τ hτ
  rw [div_one]
  exact d.col_energy hi (d.nearby hτ) l


end DeletionWitness

end Subthree.Run
