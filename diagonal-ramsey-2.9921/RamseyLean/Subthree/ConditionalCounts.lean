import Subthree.RapidDistance

/-! Prediction of a count on arbitrary small partitions. On suitable
partitions this agrees with the prediction from the original accurate
observations to all inverse logarithmic orders. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Overlaps Labels Observe Ultra
open Mixed (residual)

variable {W V L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Lists

variable [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (V i)]
  (R : Lists W L n) (S : Lists V L n) (P : Partition W n) (Q : Partition V n)

def conditioned : Lists W L n where
  μ := R.μ
  f i := estimates (R.μ i) (P.part i) (R.f i)
  k := R.k
  C := R.C
  valid := R.valid.mono fun _ hi => predicted_family hi _

variable [∀ i, DecidableEq (L i)]

def conditional : Seq (Mats W V) := (R.conditioned P).counts (S.conditioned Q)

theorem conditional_value (i : ℕ) :
    (R.conditional S P Q).val i = encode (R.μ i) (S.μ i)
      (fun j k => (law (R.μ i) (P.part i) j).mean fun v =>
        (law (S.μ i) (Q.part i) k).mean (matchesAt (R.f i) (S.f i) v)) := by
  rw [conditional,count_value]
  exact congrArg (encode (R.μ i) (S.μ i)) (funext fun j => funext fun k =>
    Mixed.prediction (R.μ i) (S.μ i) (P.part i) (Q.part i) (R.f i) (S.f i) j k)

variable {R S P Q}

theorem Observation.close (Z : Observation R) (Y : Observation S)
    (hp : P.Finer Z.cells) (hq : Q.Finer Y.cells) :
    Rapid n (R.conditional S P Q).val (Z.predicted Y).val := by
  obtain ⟨c,hc,hs⟩ := Q.size_bound
  apply Rapid.of_sq (((Mixed.budget_rate R.k S.k R.C S.C Z.slow hc).add
    (Mixed.budget_rate S.k R.k S.C R.C Y.slow Z.slow)).const 2)
  filter_upwards [R.valid,S.valid,Z.accurate,Y.accurate,hp,hq,Z.size_le,Y.size_le,hs]
    with i hi hj hz hy hu hv hr ht hw
  exact refine_extra hi hj hz hy (Rates.penalty_pos _) hu hv hr ht hw

theorem close_finer (hp : Suitable R P) (hq : Suitable S Q) {P' : Partition W n}
    {Q' : Partition V n} (hu : P'.Finer P) (hv : Q'.Finer Q) :
    Rapid n (R.conditional S P Q).val (R.conditional S P' Q').val := by
  obtain ⟨Z,hz⟩ := hp
  obtain ⟨Y,hy⟩ := hq
  exact (Z.close Y hz hy).trans (Z.close Y (hu.trans hz) (hv.trans hy)).symm

theorem uniqueness (hp : Suitable R P) (hq : Suitable S Q) {P' : Partition W n}
    {Q' : Partition V n} (hp' : Suitable R P') (hq' : Suitable S Q') :
    Rapid n (R.conditional S P Q).val (R.conditional S P' Q').val :=
  (close_finer hp hq (P.merge_left P') (Q.merge_left Q')).trans
    (close_finer hp' hq' (P.merge_right P') (Q.merge_right Q')).symm

theorem projection (hn : Tendsto n U atTop) (hp : Suitable R P) (hq : Suitable S Q) :
    project n (image (R.counts S)) =
      image (R.counts S) - image (R.conditional S P Q) := by
  obtain ⟨Z,hz⟩ := hp
  obtain ⟨Y,hy⟩ := hq
  rw [(Z.close Y hz hy).equal hn]
  exact Z.projected_counts Y hn

end Lists
end Subthree.Frob
