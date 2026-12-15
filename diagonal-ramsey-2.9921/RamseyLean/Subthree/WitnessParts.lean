import Subthree.BulkSmall

/-! Split the column mean into the two weighted contributions and identify the projected statistic on the row support. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}


def base (i : ℕ) (l : Bool) := Features.expect (d.ρ i) (R.bias d.j d.t l i)

def gain (i : ℕ) (l : Bool) (u : R.Row i) :=
  Bulk.part (d.ρ i) (R.bias d.j d.t l i) (fun v => d.w i v u)

def kept (i : ℕ) (l : Bool) (u : R.Row i) :=
  Bulk.part (d.ρ i) (R.bias d.j d.t l i) (d.K i u)

def lost (i : ℕ) (l : Bool) (u : R.Row i) :=
  Bulk.part (d.ρ i) (R.bias d.j d.t l i) (fun v => 1 - d.K i u v)

lemma split_base (i : ℕ) (l : Bool) (u : R.Row i) (y : R.Col i) :
    d.base i l y = d.kept i l u y + d.lost i l u y := by
  rw [base,Features.expect,kept,lost,Bulk.part,Bulk.part,← Weights.mean_add]
  exact Ent.eq_mean _ fun _ _ => by ring

lemma kept_gain (hi : d.Ready i) (l : Bool) (u : R.Row i)
    (hu : 0 < (d.σ i).mass u) (y : R.Col i) :
    d.kept i l u y = d.mass i u * d.gain i l u y := by
  rw [kept,gain,Bulk.part,Bulk.part,← Weights.mean_scale]
  exact Ent.eq_mean _ fun v _ => by rw [← mul_assoc,d.mass_w hi v u hu]

lemma fluct_eq (hi : d.Ready i) (l : Bool) (u : R.Row i)
    (hu : 0 < (d.σ i).mass u) (y : R.Col i) :
    d.fluct i l u y = d.gain i l u y - d.base i l y := by
  rw [fluct,Bulk.proj,rowVec,biasVec,Bulk.columns,Bulk.columns,Features.scalar_inner,
    gain,Bulk.part,base,Features.expect,← Weights.mean_sub]
  exact Ent.eq_mean _ fun v _ => by rw [deviations,d.w_mean hi u hu,sub_mul,one_mul]

lemma fluct_bound (i : ℕ) (l : Bool) (u : R.Row i) (y : R.Col i) :
    d.fluct i l u y ^ 2 ≤ (d.width^2)^2 := by
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (sq_nonneg d.width),pow_two]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (d.rowVec_bound i u)
    (d.biasVec_bound i l y) (norm_nonneg _) d.width_pos.le)


end DeletionWitness

end Subthree.Run
