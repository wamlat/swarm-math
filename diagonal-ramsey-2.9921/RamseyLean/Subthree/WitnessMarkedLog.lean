import Subthree.SamplingEntropyBound

/-! Omit one factor from the row product and replace it by its entropy contribution. No division by a possibly vanishing edge is required. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def rowLog (i : ℕ) (r : Round R i) (x : Outcome R i) :=
  (d.σ i).mean fun u => d.W i x u * log (d.K i u (pick x r))

def blockLog (i : ℕ) (r : Round R i) (v : Path R i) (u : R.Row i) :=
  Sampling.block (slots R i) r v (fun t => edgeLog (d.K i) t u)

lemma conditional_log (hi : d.Ready i) (v : Path R i) (u : R.Row i)
    (hu : 0 < (d.σ i).mass u) (r : Round R i) :
    (choices R i).mean (fun a => d.W i (v,a) u * log (d.K i u (pick (v,a) r))) =
      d.rowProduct i v (univ.erase r) u * d.blockLog i r v u := by
  let F := fun (t : Round R i) (b : Slot R i) => d.w i (v (index t b)) u
  let z := fun b => log (d.K i u (v (index r b)))
  have he : d.mass i u * (slots R i).mean (fun b => F r b*z b) = d.blockLog i r v u := by
    rw [← Weights.mean_scale]
    unfold F z blockLog Sampling.block
    exact Ent.eq_mean _ fun b _ => by rw [← mul_assoc,d.mass_w hi _ u hu]; rfl
  have ht := draws_mark (slots R i) F z r
  simp only [W,mul_assoc,Weights.mean_scale]
  change d.goodMass i v u * ((choices R i).mean (fun a => (∏ t, F t (a t))*z (a r))) = _
  rw [choices,ht,← he,goodMass,rowProduct]
  change _ = hit (d.Good i v u) * (∏ t ∈ univ.erase r, (slots R i).mean (F t)) * _
  ring


end DeletionWitness

end Subthree.Run
