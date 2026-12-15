import Subthree.WitnessCaps

/-! The integrated error estimate on the central set, uniform over all supported column tests. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}


lemma exceptions (l : Bool) : ∀ᶠ i in U, ∀ g, d.Supported i l g →
    ∀ K : ℝ, 1 ≤ K → Bulk.Exceptions (d.σ i) (R.columnWeights l i) g
      (d.fluct i l) (R.pwr i) (eps (R.pwr i)) K := by
  have h₁ := Bulk.threshold ((Degree.const (2*(d.width^2)^2)).weaken (by norm_num))
    (by decide : 2 < 50)
  have h₂ := Bulk.cap_threshold (d.level_degree l) (scale R l) 2
  filter_upwards [d.ready,d.caps l,R.pwr_limit.eventually h₁,R.pwr_limit.eventually h₂,
    R.pwr_limit.eventually (Bulk.eps_margin d.pos)] with i hi hp hd ht hm g hg K hk
  apply Bulk.parts (Y := d.kept i l) (Z := d.lost i l) (R.pwr_pos i) hk
    (sq_nonneg _) hd ht
  · exact fun u => hp _ (d.K_range i u)
  · exact fun u => hp _ fun v => ⟨sub_nonneg.mpr (d.K_range i u v).2,
      sub_le_self _ (d.K_range i u v).1⟩
  · exact fun u _ => d.fluct_bound i l u
  intro u hu y hy hy' hz'
  refine Bulk.centered_small (eps_pos (Nat.cast_pos.mp (R.pwr_pos i)))
    (d.mass_range i u) (hm.trans (d.high hi u hu)) ?_ (d.split_base i l u y)
    (hg y hy) hy' hz'
  rw [d.kept_gain hi l u hu,d.fluct_eq hi l u hu,sub_add_cancel]


end DeletionWitness

end Subthree.Run
