import Subthree.PairedRow

/-! Keep the spectral projection and the retained positive part at a lower cutoff. -/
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

variable {A : K → Matrix J I ℝ}

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

structure LowerCut (X P Y : Matrix I I ℝ) (δ b : ℝ) : Prop where
  proj : IsProj P
  large : (X-δ • P).PosSemidef
  pos : Y.PosSemidef
  below : (X-Y).PosSemidef
  upper : (b • P-Y).PosSemidef
  tail : Op (X-Y) δ

theorem lower_cut (hx : X.PosSemidef) (ho : Op X b) (hb : 0 ≤ b) (hd : 0 < δ) :
    ∃ P Y, LowerCut X P Y δ b := by
  classical
  obtain ⟨q,d,rfl⟩ := axes X (positive_symm hx)
  have hn : ∀ i, 0 ≤ d i := by
    have he := hx.conjTranspose_mul_mul_same q.Q
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,q.diag,Matrix.posSemidef_diagonal_iff] at he
    exact he
  let p i := sharp δ (d i)
  let u i := d i * p i
  have he (i : I) :
      p i * p i = p i ∧ δ*p i ≤ d i ∧ 0 ≤ u i ∧ u i ≤ d i ∧ u i ≤ b*p i ∧
      |d i-u i| ≤ δ := by
    have hl := hn i
    have hg := (le_abs_self _).trans (q.entries hb ho i)
    unfold u p sharp
    split
    · next ht => simpa [hl,hg,hd.le] using ht.le
    · next ht => simp [hl,abs_of_nonneg hl,le_of_not_gt ht]
  refine ⟨q.mat p,q.mat u,⟨q.symm _,?_⟩,?_,axes_positive _ fun i => (he i).2.2.1,?_,?_,?_⟩
  · rw [← q.mul]
    exact congrArg q.mat (funext fun i => (he i).1)
  · rw [← q.smul,← q.sub]
    exact axes_positive _ fun i => sub_nonneg.mpr (he i).2.1
  · rw [← q.sub]
    exact axes_positive _ fun i => sub_nonneg.mpr (he i).2.2.2.1
  · rw [← q.smul,← q.sub]
    exact axes_positive _ fun i => sub_nonneg.mpr (he i).2.2.2.2.1
  · rw [← q.sub]
    exact q.operator hd.le fun i => (he i).2.2.2.2.2


end Localize

end Residual

end Subthree.Frob
