import Subthree.CommonDecomposition

/-! Restricting to a rectangle is a bounded operation on row
kernels. Restricting the generators to rows is sufficient for
invariance of the closed product space. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

variable [∀ i, DecidableEq (I i)]

abbrev Sets (I : ℕ → Type) := ∀ i, Finset (I i)

def indicator (s : Sets I) : Multiplier I I where
  T i := Matrix.diagonal (fun j => if j ∈ s i then (1:ℝ) else 0)
  C := 1
  nn := zero_le_one
  bound := by
    refine Eventually.of_forall fun i => Op.diag zero_le_one fun j => ?_
    split <;> simp

lemma indicator_symm (s : Sets I) (i : ℕ) :
    ((indicator s).T i)ᵀ = (indicator s).T i := Matrix.diagonal_transpose _

def rect (s t : Sets I) : Space (Mats I I) →L[ℝ] Space (Mats I I) :=
  ((indicator t).right I).lift.comp ((indicator s).left I).lift

namespace Generator
variable {G : Set (Generator I J n)}

def Restricts (G : Set (Generator I J n)) :=
  ∀ (s : Sets I) (X : Generator I J n), X ∈ G →
    ∃ Y ∈ G, ∀ i, Y.T i = (indicator s).T i * X.T i

lemma Restricts.factor (h : Restricts G) (s t : Sets I) (x : Space (Mats I I))
    (hx : x ∈ factors G) : rect s t x ∈ factors G := by
  obtain ⟨X,hx,Y,hy,rfl⟩ := hx
  obtain ⟨A,ha,hA⟩ := h s X hx
  obtain ⟨B,hb,hB⟩ := h t Y hy
  refine ⟨A,ha,B,hb,?_⟩
  rw [rect,ContinuousLinearMap.comp_apply,← Multiplier.left_projection,
    ← Multiplier.right_projection,Maps.lift_image,Maps.lift_image]
  apply congrArg (project n)
  apply congrArg Ultra.image
  apply Ultra.Seq.ext
  intro i
  change A.T i * (B.T i)ᵀ = (indicator s).T i * (X.T i * (Y.T i)ᵀ) * (indicator t).T i
  rw [hA,hB,Matrix.transpose_mul,indicator_symm,Matrix.mul_assoc,Matrix.mul_assoc,
    Matrix.mul_assoc]

theorem Restricts.invariant (h : Restricts G) (s t : Sets I) {x : Space (Mats I I)}
    (hx : x ∈ generated G) : rect s t x ∈ generated G := by
  let M := Submodule.span ℝ (factors G)
  have hs : M ≤ M.comap (rect s t).toLinearMap := by
    apply Submodule.span_le.mpr
    exact fun y hy => Submodule.subset_span (h.factor s t y hy)
  have hm : Set.MapsTo (rect s t) (M : Set _) (M : Set _) := fun _ h => hs h
  exact hm.closure (rect s t).continuous hx

end Generator
end Subthree.Frob
