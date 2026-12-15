import Subthree.WickModel

/-! Convergence of Wick predictions against every weighted pairing, using orthogonality to remove the other matchings. -/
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

lemma candidate_test (hd : Diffuse μ x) (e : Bool × D ≃ A) (f : D → Mask W) (E : Event W) :
    ⟪Ultra.image (pairedVector h e f),model (candidate A h) E⟫ =
      ∏ d, ⟪Ultra.image (mass Bool h (f d)),average (h.rows Bool) E⟫ := by
  have he := contraction e (fun d => mass Bool h (f d))
    (fun d => hd.pair h Fintype.card_bool (f d)) (cov_symmetric h E)
  simp only [cov,cellSeq_image] at he
  exact he

theorem test_limit (hd : Diffuse μ x) (hp : Exhausts (h.rows Bool) p b)
    (hu : Uniform (h.rows Bool) M) (f : Mask W) (u : Space (Slots A I)) (hv : u ∈ pairTerms h A) :
    Tendsto (fun l => ⟪u,(p l).predict μ (model (candidate A h)) f⟫) atTop
      (𝓝 ⟪u,actual (h.rows A) f⟫) := by
  obtain ⟨D,_,_,e,g,rfl⟩ := hv
  simp only [predict,inner_sum,real_inner_smul_right,candidate_test hd]
  exact hp.factor_test (h := h) hu e (fun d => mass Bool h (g d)) f


end Wick

end Subthree.Frob
