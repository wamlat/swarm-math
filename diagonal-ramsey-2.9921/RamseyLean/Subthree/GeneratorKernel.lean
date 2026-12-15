import Subthree.EnergyControl

/-! A positive row operator perpendicular to the product space
kills every rectangular vector in the underlying closed span. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace RowOp
variable {D : RowOp I n} {G : Set (Generator I J n)}

lemma kills (hp : D.Positive) (h : D.elem ∈ (Generator.generated G)ᗮ) :
    Support.span G ≤ LinearMap.ker (D.act J).toLinearMap := by
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro _ ⟨A,ha,rfl⟩
    apply annihilate hp
    rw [← D.pair]
    exact ((Submodule.mem_orthogonal _ _).mp h _ (Generator.pair_mem ha ha)).le
  exact (D.act J).isClosed_ker

def Dominated (D : RowOp I n) (B : Multiplier I K) :=
  ∀ᶠ i in U, (B.T i * (B.T i)ᵀ - D.T i).PosSemidef

theorem Dominated.bound {B : Multiplier I K} (h : D.Dominated B)
    (x : Space (Mats I J)) : ⟪x,D.act J x⟫ ≤ ‖(B.adj.left J).lift x‖^2 := by
  obtain ⟨u,rfl⟩ := representative x
  rw [act,Maps.lift_image,Maps.lift_image]
  apply le_of_tendsto_of_tendsto (image_inner _ _) ((image_norm _).pow 2)
  filter_upwards [h] with i hi
  change ⟪u.val i,D.T i*u.val i⟫ ≤ ‖(B.T i)ᵀ*u.val i‖^2
  have ht := positive_energy hi (u.val i)
  rw [Matrix.sub_mul,inner_sub_right,Matrix.mul_assoc,← Matrix.transpose_transpose (B.T i),
    ← move_left,Matrix.transpose_transpose,real_inner_self_eq_norm_sq] at ht
  exact sub_nonneg.mp ht

end RowOp
end Subthree.Frob
