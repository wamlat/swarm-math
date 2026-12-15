import Subthree.RemovedTest

/-! It suffices to rule out nonzero matched cuts with both projections in the quadratic rank budget. -/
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

  {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]

variable (g : B ⊕ C ≃ A) (z y : Seq (Slots A I))

lemma sparse_of_cuts (hn : Tendsto n U atTop)
    (h : ∀ P Q, Match g z P Q → Budget n P → Budget n Q →
      image (applyRight g g z P) = 0) : Sparse n g z := by
  intro J _ X hx
  obtain ⟨L,hL,hu⟩ := hx
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ha : 0 < (ε/2)/√L := by positivity
  obtain ⟨P,Q,hm,hp,hq,ht⟩ := power_cuts g z hn ha
  have hl := (image_zero _).mp (h P Q hm hp hq)
  filter_upwards [hl.eventually (gt_mem_nhds (half_pos he)),ht,X.bound,hu,
    hn.eventually (eventually_gt_atTop 0)] with i h₁ h₂ h₃ h₄ h₅
  rw [Real.dist_eq,sub_zero,abs_norm]
  have hh := removed_test h₃ h₂ (by exact_mod_cast h₅) ha hL.le h₄
  rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hL).ne',← applied g g z P,mat_norm] at hh
  exact hh.trans_lt ((add_lt_add_left h₁ (ε/2)).trans_eq (add_halves ε))

end Retain

end Residual

end Subthree.Frob
