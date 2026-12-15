import Subthree.WitnessSafe

/-! The block increment has an exact lower bound even on excluded rows. Its two bias components sum to the block mean. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def blockLimit := d.ξ⁻¹*(1/R.c)

lemma block_identity (i : ℕ) (l : Bool) (r : Round R i) (v : Path R i)
    (u : R.Row i) (y : R.Col i) :
    1 + d.blockInc i l r v u y =
      Sampling.block (slots R i) r v (fun x => d.w i x u * d.H i l x y) := by
  unfold blockInc blockTerm Sampling.block Sampling.factors increment Sampling.term
  rw [Weights.mean_sub,Weights.mean_const]
  ring

lemma increment_range (i : ℕ) (l : Bool) (r : Round R i) (v : Path R i)
    (u : R.Row i) (y : R.Col i) :
    1 + d.blockInc i l r v u y ∈ Set.Icc (0:ℝ) d.blockLimit := by
  rw [d.block_identity]
  have hx (x : R.Row i) : d.w i x u * d.H i l x y ∈ Set.Icc (0:ℝ) d.blockLimit :=
    ⟨mul_nonneg (d.w_range i x u).1 (d.H_range i l x y).1,
     mul_le_mul (d.w_range i x u).2 (d.H_range i l x y).2 (d.H_range i l x y).1
       (inv_pos.mpr d.pos).le⟩
  exact ⟨(slots R i).mean_nonneg fun _ => (hx _).1,(slots R i).mean_le fun _ => (hx _).2⟩

lemma split_portion (i : ℕ) (l : Bool) (r : Round R i) (v : Path R i)
    (u : R.Row i) (y : R.Col i) :
    d.blockBias i l r v y = d.portion i l (d.K i u) r v y +
      d.portion i l (fun x => 1-d.K i u x) r v y := by
  unfold blockBias portion Sampling.block
  rw [← Weights.mean_add]
  exact Ent.eq_mean _ fun _ _ => by ring


end DeletionWitness

end Subthree.Run
