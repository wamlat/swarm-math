import Subthree.TransferAccuracy

/-! A continuity criterion for transporting rectangular subspaces
between weighted spaces with different vertex sets. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Multiplier

lemma dist_sq (A : Multiplier I K) (X : Generator K J n) (Y : Generator I J n)
    (c : ℝ) {ε : ℝ}
    (h : ∀ᶠ i in U, (n i:ℝ)⁻¹ * ‖A.T i * X.T i - c • Y.T i‖^2 ≤ ε) :
    dist ((A.left J).lift X.elem) (c • Y.elem) ^ 2 ≤ ε := by
  rw [Generator.elem,Generator.elem,Maps.lift_image,← Ultra.image_smul]
  apply le_of_tendsto ((image_dist _ _).pow 2)
  filter_upwards [h] with i hi
  change dist (A.T i * ((√(n i:ℝ))⁻¹ • X.T i)) (c • ((√(n i:ℝ))⁻¹ • Y.T i)) ^ 2 ≤ _
  rw [dist_eq_norm_sub,Matrix.mul_smul,smul_comm c,← smul_sub,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hi

lemma carries (A : Multiplier I K) {G : Set (Generator K J n)} {H : Set (Generator I J n)}
    (h : ∀ X ∈ G, (A.left J).lift X.elem ∈ Support.span H) :
    ∀ x ∈ Support.span G, (A.left J).lift x ∈ Support.span H := by
  have hs : Support.span G ≤ (Support.span H).comap (A.left J).lift.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨X,hx,rfl⟩
      exact h _ hx
    exact (Submodule.span ℝ (Generator.elem '' H)).isClosed_topologicalClosure.preimage
      (A.left J).lift.continuous
  exact fun _ hx => hs hx

end Multiplier
end Subthree.Frob
