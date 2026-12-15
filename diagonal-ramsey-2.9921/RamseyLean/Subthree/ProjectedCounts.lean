import Subthree.ListLimits

/-! Projection identity for two weighted list counts. Each observation
can have its own initial partition and observation law. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Overlaps Labels Observe Ultra
open Mixed (residual)

variable {W V L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Lists

def counts [∀ i, DecidableEq (L i)] (R : Lists W L n) (S : Lists V L n) :
    Seq (Mats W V) := Ultra.Seq.mk _ (controlled_product R.controlled S.controlled)

lemma count_value [∀ i, DecidableEq (L i)] (R : Lists W L n) (S : Lists V L n) (i : ℕ) :
    (R.counts S).val i = encode (R.μ i) (S.μ i) (matchesAt (R.f i) (S.f i)) :=
  (match_rows _ _ _ _).symm

namespace Observation
variable [∀ i, DecidableEq (L i)]
  [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (V i)]
  {R : Lists W L n} {S : Lists V L n}
  (Z : Observation R) (Y : Observation S)

def predicted : Seq (Mats W V) :=
  Ultra.Seq.mk _ (controlled_product Z.controlled_prediction Y.controlled_prediction)

def rest : Seq (Mats W V) :=
  Ultra.Seq.mk _ (controlled_product Z.controlled_remainder Y.controlled_remainder)

theorem prediction_value (i : ℕ) :
    (Z.predicted Y).val i = encode (R.μ i) (S.μ i)
      (fun j k => (law (R.μ i) (Z.z i) j).mean fun v =>
        (law (S.μ i) (Y.z i) k).mean (matchesAt (R.f i) (S.f i) v)) := by
  have he := match_rows (R.μ i) (S.μ i)
    (estimates (R.μ i) (Z.z i) (R.f i)) (estimates (S.μ i) (Y.z i) (S.f i))
  have hh := funext fun j => funext fun k =>
    Mixed.prediction (R.μ i) (S.μ i) (Z.z i) (Y.z i) (R.f i) (S.f i) j k
  rw [hh] at he
  exact he.symm

theorem split_counts (hn : Tendsto n U atTop) :
    image (R.counts S) - image (Z.rest Y) = image (Z.predicted Y) := by
  apply sub_eq_zero.mp
  exact (image_zero (R.counts S - Z.rest Y - Z.predicted Y)).mpr (Z.error_limit Y hn)

theorem rest_fixed (hn : Tendsto n U atTop) :
    project n (image (Z.rest Y)) = image (Z.rest Y) :=
  fixed_product Z.controlled_remainder Y.controlled_remainder
    (Z.approximable hn) (Y.approximable hn)

theorem prediction_zero (hn : Tendsto n U atTop) :
    project n (image (Z.predicted Y)) = 0 :=
  small_product (Z.small hn) (Y.small hn) _ (Eventually.of_forall fun _ => rfl)

theorem projected_counts (hn : Tendsto n U atTop) :
    project n (image (R.counts S)) = image (R.counts S) - image (Z.predicted Y) := by
  have he := Z.split_counts Y hn
  have hp := congrArg (project n) he
  rw [map_sub,Z.rest_fixed Y hn,Z.prediction_zero Y hn,sub_eq_zero] at hp
  exact hp.trans (by rw [← he,sub_sub_cancel])

end Observation
end Lists
end Subthree.Frob
