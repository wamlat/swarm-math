import Subthree.PositiveRoot

/-! Positive pieces of row operators on the original spaces.
Every piece inherits both uniform bounds. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace RowOp

def Positive (D : RowOp I n) := ∀ i, (D.T i).PosSemidef

namespace Positive
variable {D : RowOp I n} (hd : D.Positive) (E : Projector I)

lemma symmetric : D.Positive → D.Symmetric :=
  fun h => Eventually.of_forall fun i => positive_symm (h i)

def root (i : ℕ) : PositiveRoot (D.T i) := (positive_root (hd i)).some

def piece : RowOp I n where
  T i := (hd.root i).S * E.P i * (hd.root i).S
  C := D.C
  nn := D.nn
  bound := by
    filter_upwards [D.bound] with i hi
    have h : Op (hd.root i).S (√D.C) := (hd.root i).op D.nn hi
    have he : Op ((hd.root i).S * E.P i * (hd.root i).S) (√D.C * 1 * √D.C) :=
      Op.trans (Op.trans h (Real.sqrt_nonneg _) (E.proj i).bound)
        (mul_nonneg (Real.sqrt_nonneg _) zero_le_one) h
    rwa [mul_one,Real.mul_self_sqrt D.nn] at he
  hs := by
    obtain ⟨c,hc⟩ := D.hs.bound
    apply Controlled.of_bound (C := c)
    filter_upwards [hc] with i hi
    apply le_trans _ hi
    rw [norm_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left ((hd.root i).contract (E.proj i)) (norm_nonneg _)

lemma piece_pos : (hd.piece E).Positive :=
  fun i => (hd.root i).sandwich (E.proj i)

include hd in
lemma piece_eq (h : E.right I D.elem = E.left I D.elem) :
    E.right I D.elem = (hd.piece E).elem := by
  rw [elem,Projector.right,Maps.lift_image,elem,image_eq]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (D.commute E h)
  · exact Eventually.of_forall fun _ => dist_nonneg
  filter_upwards with i
  change dist (((n i:ℝ)⁻¹ • D.T i)*E.P i)
    ((n i:ℝ)⁻¹ • ((hd.root i).S*E.P i*(hd.root i).S)) ≤ _
  rw [dist_eq_norm,Matrix.smul_mul,← smul_sub,norm_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left ((hd.root i).estimate _) (norm_nonneg _)

theorem common {G : Set (Generator I J n)}
    (h : Generator.target G D = E.right I D.elem) :
    Generator.target G D = E.left I D.elem ∧ Generator.target G D = (hd.piece E).elem := by
  have ha := D.both E hd.symmetric h
  exact ⟨ha,h.trans (hd.piece_eq E (h.symm.trans ha))⟩

end Positive
end RowOp
end Subthree.Frob
