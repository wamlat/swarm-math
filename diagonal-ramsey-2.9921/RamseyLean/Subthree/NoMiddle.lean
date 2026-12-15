import Subthree.ExcludeMiddle

/-! The middle spectrum cannot retain a fixed positive fraction of total regression mass. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Localize
variable {W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (I i)]
  [∀ i, DecidableEq (J i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}

  {y : ∀ i, W i → Vec (J i)} {r D B M d b a C q ξ ε η δ τ K₁ : ℝ}

theorem no_middle (hn : Tendsto n U atTop)
    (hx : ∀ᶠ i in U, Projected (μ i) (x i) (n i) q) :
    ¬ HasMiddle μ x J n D := by
  rintro ⟨r,B,ε,H,K₁,ξ,hr,_,_,hh,ht,hξ,he⟩
  obtain ⟨l,hs,hl⟩ := Middle.tail_choice (C := Middle.price r D B H K₁ q) hξ
  have hf := he (2^l) (1/2^l) (by positivity) (by positivity)
  obtain ⟨i,hi,hp,f,hf⟩ :=
    ((hn.eventually (eventually_ge_atTop (2^(2*l)))).and (hx.and hf)).exists
  exact Middle.exclude f hp hr.le hh ht.le hs hl hi hf


end Localize

end Residual

end Subthree.Frob
