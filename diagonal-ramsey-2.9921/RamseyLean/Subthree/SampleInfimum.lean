import Subthree.SampleBlockTables

/-! Minimize limiting squared error over all bounded tables with fixed finite alphabets. -/
noncomputable section
namespace Subthree.Frob.Tables
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Labels.Samples Cells
open Frob.Residual.Retain.Chaos (clipped clipped_mem)
open scoped Topology Classical
variable {W V L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)] [∀ i, Fintype (L i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {K : ∀ i, W i → V i → ℝ} {M a b ε : ℝ}

def cost (μ : ∀ i, Weights (W i)) (ν : ∀ i, Weights (V i))
    (K : ∀ i, W i → V i → ℝ) (P : Table W V M) (i : ℕ) :=
  risk (μ i) (ν i) (capped M (K i)) (P.val i)

def prices (μ : ∀ i, Weights (W i)) (ν : ∀ i, Weights (V i))
    (K : ∀ i, W i → V i → ℝ) (M : ℝ) :=
  {x : ℝ | ∃ P : Table W V M, x = limit (cost μ ν K P)}

lemma cost_tendsto (μ : ∀ i, Weights (W i)) (ν : ∀ i, Weights (V i))
    (K : ∀ i, W i → V i → ℝ) (hM : 0 ≤ M) (P : Table W V M) :
    Tendsto (cost μ ν K P) U (𝓝 (limit (cost μ ν K P))) := by
  apply Bounded.converges
  refine ⟨M^2,Eventually.of_forall fun i => ?_⟩
  rw [cost,abs_of_nonneg (risk_nn _ _ _ _)]
  exact risk_le _ _ (fun _ _ => clipped_mem hM _) (P.mem i)

lemma optimal (μ : ∀ i, Weights (W i)) (ν : ∀ i, Weights (V i))
    (K : ∀ i, W i → V i → ℝ) (hM : 0 ≤ M) :
    ∃ b : ℝ, (∀ P : Table W V M, b ≤ limit (cost μ ν K P)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ P : Table W V M, limit (cost μ ν K P) < b+ε := by
  have h : BddBelow (prices μ ν K M) := by
    use 0
    rintro z ⟨P,rfl⟩
    exact ge_of_tendsto (cost_tendsto μ ν K hM P) (Eventually.of_forall fun _ => risk_nn _ _ _ _)
  have hu : (prices μ ν K M).Nonempty := ⟨_,blank W V hM,rfl⟩
  refine ⟨sInf (prices μ ν K M),fun P => csInf_le h ⟨P,rfl⟩,?_⟩
  intro ε he
  obtain ⟨x,⟨P,rfl⟩,hx⟩ := exists_lt_of_csInf_lt hu (lt_add_of_pos_right _ he)
  exact ⟨P,hx⟩

end Subthree.Frob.Tables
