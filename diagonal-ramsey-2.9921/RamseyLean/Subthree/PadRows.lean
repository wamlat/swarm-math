import Subthree.FormOrientations

/-! Zero extension into a common input space preserves lengths and inner products of each family. -/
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

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}


variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}
  {U H : Type} [Fintype U] [Fintype H]

open Padded
variable [DecidableEq H] [DecidableEq U] {E : I ↪ H} {F : J ↪ U}

def padRows (E : I ↪ H) (x : W → Vec I) := projectRows (slot E)ᵀ x

omit [Fintype W] in
lemma pad_read (E : I ↪ H) (x : W → Vec I) (i : W) :
    slot E * padRows E x i = x i := by
  classical
  rw [padRows,projectRows,← Matrix.mul_assoc,Padded.cancel,Matrix.one_mul]

omit [Fintype W] in
lemma pad_inner (E : I ↪ H) (x : W → Vec I) (i j : W) :
    ⟪padRows E x i,padRows E x j⟫ = ⟪x i,x j⟫ := by
  exact (move_left (slot E)ᵀ (x i) (padRows E x j)).trans
    (by rw [Matrix.transpose_transpose,pad_read])

lemma pad_energy (E : I ↪ H) (μ : Weights W) (x : W → Vec I) :
    Coupling.energy μ (padRows E x) = Coupling.energy μ x := by
  simp only [Coupling.energy,padRows,projectRows,slot_norm]

lemma pad_envelope {G : ℕ → ℝ} (E : I ↪ H) (hx : Slots.Envelope μ x G) :
    Slots.Envelope μ (padRows E x) G :=
  hx.map (Op.transpose (slot_bound E) zero_le_one)

lemma ThreeOps.pad (h : ThreeOps μ n x y z b) (E : J ↪ H) (F : K ↪ U) :
    ThreeOps μ n x (padRows E y) (padRows F z) b :=
  h.transport (Op.transpose (slot_bound E) zero_le_one) (Op.transpose (slot_bound F) zero_le_one)

end Localize

end Residual

end Subthree.Frob
