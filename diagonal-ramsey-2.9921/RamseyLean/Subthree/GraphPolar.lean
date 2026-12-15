import Subthree.PolarReduction

/-! The graph remainder satisfies the polar estimate of Section 23 uniformly over every finite index space. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}

variable {E F Z : Projector R.Row}

open Residual Residual.Flat
open scoped Classical
namespace ThreePieces
variable (h : R.ThreePieces E F Z)
include h


open Residual.Localize

theorem polar (j : Bool) {C B D η : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hd : 0 ≤ D) (he : 0 < η) (q : ℝ) :
    ∀ᶠ i in U, Polar (R.rowWeights i) (R.pieceVectors Z j i) (R.pwr i) C B q D η := by
  let f := Weighted.momentBound (tailRate (s.price j) R.δ R.c)
    (2*Weighted.rowBudget (s.price j) R.δ)
  let M := |f 4| + |f 8|
  have hm : 0 ≤ M := by unfold M; positivity
  obtain ⟨A,E',ε,ha,he',hp,ht⟩ := polar_reduction hc hb hd hm he q
  filter_upwards [R.piece_prior j,h.square_test j ha he' hp] with i hi hs
  intro J K _ _ y z hy hy' hz hv
  have h₄ : Tensor.gramMoment (R.rowWeights i) (R.pieceVectors Z j i) 4 ≤ M :=
    (higher_prior (hi Z).1 4).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have h₈ : Tensor.gramMoment (R.rowWeights i) (R.pieceVectors Z j i) 8 ≤ M :=
    (higher_prior (hi Z).1 8).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
  exact ht (l := R.pwr i) h₄ h₈ hs y z hy hy' hz hv


end ThreePieces

end Subthree.Run
