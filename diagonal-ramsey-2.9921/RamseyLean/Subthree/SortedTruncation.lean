import Subthree.TrimStep

/-! Induction over the number of requested cuts produces simultaneous bounds with constants independent of the coordinate dimension. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Trim
open Retain
open Localize.Fork (same_size same_op identity_op)
open Quad (kron flatten kron_op)

open Slots
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty I]
  {S T B C₀ D E : Finset A} {z y : Vec (A → I)}
  {d q t ε δ : ℝ}

variable {m x : Vec (A → I)} {H₀ ξ τ : ℝ}

variable {R₀ : Finset (Finset A)} {j : ℕ}

theorem Ready.trim (h : Ready x m n H₀ a δ ε) (hr : Schedule R₀) (hc : R₀.card = j) :
    ∃ y, Stage x m y n H₀ a δ ε R₀ j := by
  induction j generalizing R₀ with
  | zero =>
    rw [card_eq_zero.mp hc]
    exact ⟨_,h.start⟩
  | succ j ih =>
    obtain ⟨S,hs,hm⟩ := R₀.exists_max_image card (card_pos.mp (by omega))
    obtain ⟨z,hz⟩ := ih (hr.before hm) (by rw [card_erase_of_mem hs,hc]; omega)
    obtain ⟨y,hy⟩ := delete_exists S z (h.size.trans_le h.cutoff)
    exact ⟨y,step h hy hr hs hm hz⟩

lemma Stage.all_bounds (hh : Stage x m z n H₀ a δ ε (targets A) j)
    (ha : 0 < a) (hs : S.Nonempty) (hc : Sᶜ.Nonempty) : Op (cut S z) (cap a j) := by
  intro _ _ X
  rcases le_total S.card Sᶜ.card with hl|hl
  · exact hh.bound S (target_iff.mpr ⟨hs,hl⟩) X
  have hu : Sᶜ ∈ targets A := target_iff.mpr ⟨hc,by rwa [compl_compl]⟩
  exact complement_back (ha.le.trans (cap_ge ha j)) (hh.bound _ hu) X

end Trim

end Residual

end Subthree.Frob
