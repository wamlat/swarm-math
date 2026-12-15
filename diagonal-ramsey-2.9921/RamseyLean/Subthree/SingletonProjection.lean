import Subthree.SpreadForm

/-! A projection of quadratic rank can be chosen along the whole sequence at any positive cutoff. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Retain
variable {W : ℕ → Type} [∀ i, Fintype (W i)] 
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

open Grouping

open Localize.Fork (same_op same_size joinInput identity_op)
open Quad (kron kron_op)
variable {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]
  {g : B ⊕ C ≃ A} {z y : Seq (Slots A I)} {r : ℕ}
  {M₀ N₀ : ∀ i, Mats I J i}

variable [∀ i, DecidableEq (J i)] {y : ∀ i, W i → Vec (J i)}
  {v : ∀ i, W i → Vec (K i)} {t : ℝ}
open Coupling
open Localize (form)

lemma choose_ordinary (ht : 0 < t) (hd : 0 < d)
    (hh : ∀ᶠ i in U, 0 < (n i:ℝ) ∧ energy (μ i) (y i) ≤ d*n i) :
    ∃ Q : Test J J, Budget n Q ∧
      ∀ᶠ i in U, Slots.Cut (μ i) (y i) (t/n i) (Q.val i) := by
  have hu (i : ℕ) : ∃ Q : Mats J J i,
      0 < (n i:ℝ) → Slots.Cut (μ i) (y i) (t/n i) Q := by
    by_cases hp : 0 < (n i:ℝ)
    · obtain ⟨Q,hq⟩ := Slots.cut_exists (μ i) (y i) (div_pos ht hp)
      exact ⟨Q,fun _ => hq⟩
    exact ⟨0,fun h => (hp h).elim⟩
  choose Q hQ using hu
  have he : ∀ᶠ i in U, Slots.Cut (μ i) (y i) (t/n i) (Q i) :=
    hh.mono fun i hi => hQ i hi.1
  refine ⟨⟨Q,he.mono fun _ hi => hi.proj.bound⟩,
    ⟨d/t,div_pos hd ht,?_⟩,he⟩
  filter_upwards [he,hh] with i hi hx
  exact discarded_rank hx.2 hx.1 ht hi

end Retain

end Residual

end Subthree.Frob
