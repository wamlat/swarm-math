import Subthree.WickTests

/-! All weighted moments are limits in tensor norm of the predicted Gaussian moments. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Wick
variable {A B D J : Type}
variable {I W : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (W i)]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
  [Fintype J] [DecidableEq J]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {h : HasMoments μ x}
  {v z : Seq (Slots Bool I)} {M c : ℝ}
open Cells

open Cells.Level
variable {p : ℕ → Level W} {b : ℝ}

theorem prediction (hd : Diffuse μ x) (hp : Exhausts (h.rows Bool) p b)
    (hu : Uniform (h.rows Bool) M) (hc : Captured h A) :
    Predicts μ p (model (candidate A h)) (actual (h.rows A)) := by
  intro f
  obtain ⟨v,hv⟩ := hp.converges (candidate_stable (h := h) A hu) f
  have hm : v ∈ pairs h A :=
    (Submodule.span ℝ (pairTerms h A)).isClosed_topologicalClosure.mem_of_tendsto hv
      (Eventually.of_forall fun l => predict_mem A h (p l) f)
  let w := actual (h.rows A) f
  have hn : v - w ∈ pairs h A := (pairs h A).sub_mem hm (hc f)
  have he : v - w ∈ (pairs h A)ᗮ := by
    apply pairs_perp h
    intro u hu'
    have hct : Continuous (fun z => ⟪u,z⟫) := by fun_prop
    have hlim := (hct.tendsto v).comp hv
    rw [inner_sub_right,sub_eq_zero]
    exact tendsto_nhds_unique hlim (test_limit (h := h) hd hp hu f u hu')
  have hvw : v = w := sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp
    ((Submodule.mem_orthogonal _ _).mp he _ hn))
  rw [hvw] at hv
  exact hv

theorem accurate (hd : Diffuse μ x) (hp : Exhausts (h.rows Bool) p b)
    (hu : Uniform (h.rows Bool) M) (hc : Captured h A) :
    Accurate μ (rowPower A x) p (candidate A h) :=
  hp.accurate (hv := h.rows A) (candidate_stable (h := h) A hu) (prediction hd hp hu hc)


end Wick

end Subthree.Frob
