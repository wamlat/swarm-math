import Subthree.CellLoss

/-! The mean squared prediction error goes to zero uniformly in the choice of all within-cell tests. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Cells
variable {W I J : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b c M : ℝ}

namespace Level
variable {P Q R : Level W}

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {t : Q.Label → P.Label} {h : HasMoments μ x} {p : ℕ → Level W} {F : Event W → G}

def Predicts (μ : ∀ i, Weights (W i)) (p : ℕ → Level W) (F : Event W → G)
    (Ψ : Mask W → G) := ∀ f, Tendsto (fun l => (p l).predict μ F f) atTop (𝓝 (Ψ f))

variable {Ψ : Mask W → G}

theorem Exhausts.loss_bound (hp : Exhausts h p b) (hs : Stable h F c)
    (hv : Predicts μ p F Ψ) (l : ℕ) {f : (p l).Label → Mask W}
    (hf : ∀ a, ∀ᶠ i in U, ∀ w, |(f a).f i w| ≤ 1) :
    (p l).loss μ F Ψ f ≤ c^2 * (b - (p l).energy h) := by
  have ht : Tendsto (fun j => (p l).loss μ F ((p j).predict μ F) f) atTop
      (𝓝 ((p l).loss μ F Ψ f)) := by
    apply tendsto_finsetSum
    intro a _
    exact ((((hv _).sub_const _).norm.pow 2).div_const _)
  apply le_of_tendsto_of_tendsto ht ((hp.approaches.sub_const _).const_mul _)
  filter_upwards [eventually_ge_atTop l] with j hj
  exact hs.loss_step (hp.nested hj) hf

theorem Exhausts.uniform_loss (hp : Exhausts h p b) (hs : Stable h F c)
    (hv : Predicts μ p F Ψ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ f : (p l).Label → Mask W,
      (∀ a, ∀ᶠ i in U, ∀ w, |(f a).f i w| ≤ 1) → (p l).loss μ F Ψ f < ε := by
  have ht := (hp.approaches.const_sub b).const_mul (c^2)
  rw [sub_self,mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds he)] with l hl
  exact fun _ hf => (hp.loss_bound hs hv l hf).trans_lt hl


end Level

end Cells

end Subthree.Frob
