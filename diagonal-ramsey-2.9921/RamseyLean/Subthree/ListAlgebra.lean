import Subthree.CoordinateDegree

/-! The coefficient algebra consists of matrices with bounded
operator norm and bounded degrees in both orientations. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
open Overlaps Labels Observe
namespace Padded
variable {W V : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (J i)] {μ : ∀ i, Weights (W i)}

def algebra (J : ℕ → Type) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] : Coeff J where
  carrier := {X | ∃ (d : ℕ) (c : ℝ), 0 ≤ c ∧
    ∀ᶠ i in U, Thin (X i) d ∧ Thin (X i)ᵀ d ∧ Op (X i) c}
  bounded := by
    rintro X ⟨d,c,hc,h⟩
    exact ⟨c,hc,h.mono fun _ hi => hi.2.2⟩
  unit := by
    refine ⟨1,1,zero_le_one,Eventually.of_forall fun i => ⟨Thin.identity,?_,?_⟩⟩
    · rw [Matrix.transpose_one]
      exact Thin.identity
    intro K _ X
    rw [Matrix.one_mul,one_mul]
  plus := by
    rintro X Y ⟨d,c,hc,h⟩ ⟨e,b,hb,g⟩
    refine ⟨d+e,c+b,add_nonneg hc hb,?_⟩
    filter_upwards [h,g] with i hi gi
    rw [Matrix.transpose_add]
    exact ⟨hi.1.plus gi.1,hi.2.1.plus gi.2.1,Op.add hi.2.2 gi.2.2⟩
  times := by
    rintro X Y ⟨d,c,hc,h⟩ ⟨e,b,hb,g⟩
    refine ⟨d*e,c*b,mul_nonneg hc hb,?_⟩
    filter_upwards [h,g] with i hi gi
    rw [Matrix.transpose_mul]
    refine ⟨hi.1.times gi.1,?_,Op.trans hi.2.2 hc gi.2.2⟩
    rw [Nat.mul_comm]
    exact gi.2.1.times hi.2.1
  scale := by
    rintro r X ⟨d,c,hc,h⟩
    refine ⟨d,|r| * c,mul_nonneg (abs_nonneg _) hc,?_⟩
    filter_upwards [h] with i hi
    rw [Matrix.transpose_smul]
    exact ⟨hi.1.scale r,hi.2.1.scale r,Op.smul hi.2.2 r⟩
  adj := by
    rintro X ⟨d,c,hc,h⟩
    refine ⟨d,c,hc,?_⟩
    filter_upwards [h] with i hi
    rw [Matrix.transpose_transpose]
    exact ⟨hi.2.1,hi.1,Op.transpose hi.2.2 hc⟩

end Padded
end Subthree.Frob
