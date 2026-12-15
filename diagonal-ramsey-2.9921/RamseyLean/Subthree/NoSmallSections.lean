import Subthree.UniformSections

/-! The projected prior rules out the small-section alternative along the entire ultrafilter. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

open Ultra

namespace Residual
open Overlaps Tensor
namespace Localize

variable {I W : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (W i)]
  [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {n : ℕ → ℕ}
  {D ξ d b a C l r : ℝ}

theorem no_small_sections (hn : Tendsto n U atTop)
    (hp : ∀ᶠ i in U, Prior (μ i) (x i) (n i) d b a C)
    (hd : 1 ≤ D) (hξ : 0 < ξ) (hl : 0 < l) (hr : l < r) :
    ¬ SmallSections μ x (fun i => (Band.fixed (μ i) (x i) (n i) l r).z) n D ξ := by
  intro hs
  obtain ⟨M,η,N,hm,he,h⟩ := uniform_sections hd hξ d b a C
  have ht : Tendsto (fun i => (n i:ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hn
  obtain ⟨i,hi,hp',hu⟩ := ((ht.eventually (eventually_ge_atTop N)).and
    (hp.and (hs M η hm he))).exists
  exact hu (h _ hi hp' hl hr)

end Localize

end Residual

end Subthree.Frob
