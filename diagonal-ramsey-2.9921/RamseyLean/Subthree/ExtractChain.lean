import Subthree.PackTwo

/-! Compose right actions and extract generator vectors from
identities that hold on a large set of finite indices. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Multiplier
variable (A : Multiplier I J) (B : Multiplier J K)

def times : Multiplier I K where
  T i := A.T i * B.T i
  C := A.C * B.C
  nn := mul_nonneg A.nn B.nn
  bound := by
    filter_upwards [A.bound,B.bound] with i ha hb
    exact Op.trans ha A.nn hb

lemma times_right (x : Space (Mats L I)) :
    ((A.times B).right L).lift x = (B.right L).lift ((A.right L).lift x) := by
  obtain ⟨u,rfl⟩ := representative x
  rw [Maps.lift_image,Maps.lift_image,Maps.lift_image]
  exact congrArg Ultra.image (Ultra.Seq.ext fun i =>
    (Matrix.mul_assoc (u.val i) (A.T i) (B.T i)).symm)

end Multiplier

lemma Generator.Extracts.trans {X Y Z : Generator I J n} (h : X.Extracts Y) (g : Y.Extracts Z) :
    X.Extracts Z := by
  obtain ⟨A,ha⟩ := h
  obtain ⟨B,hb⟩ := g
  exact ⟨A.times B,by rw [Multiplier.times_right,ha,hb]⟩

lemma Padded.extracts {A B : Generator I J n}
    (h : ∀ᶠ i in U, Padded.Recovers (A.T i) (B.T i)) : A.Extracts B := by
  unfold Padded.Recovers at h
  obtain ⟨R,hR⟩ := witnesses h
  let V : Multiplier J J := ⟨R,1,zero_le_one,hR.mono fun _ h => h.1⟩
  refine ⟨V,?_⟩
  rw [Generator.elem,Generator.elem,Maps.lift_image,image_eq]
  apply tendsto_const_nhds.congr'
  filter_upwards [hR] with i hi
  change 0 = dist (((√(n i:ℝ))⁻¹ • A.T i)*R i) ((√(n i:ℝ))⁻¹ • B.T i)
  rw [Matrix.smul_mul,hi.2,dist_self]

end Subthree.Frob
