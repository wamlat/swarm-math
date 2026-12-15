import Subthree.WeakInsertion

/-! Pass from the coefficient algebra to the capped inverse used
to construct the support of a finite family. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

variable [∀ i, DecidableEq (J i)]

namespace Coeff

def cap (q : ∀ i, Axes (J i)) (d : ∀ i, J i → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Multiplier J J where
  T i := (q i).capped δ (d i)
  C := 1/δ
  nn := by positivity
  bound := Eventually.of_forall fun i => (q i).capped_op hδ (d i)

variable {F : Coeff J} {q : ∀ i, Axes (J i)} {d : ∀ i, J i → ℝ}

theorem Approximates.adherent (ha : F.Approximates n (fun i => (q i).mat (d i)))
    {δ : ℝ} (hδ : 0 < δ) : F.Adherent n (cap q d hδ) := by
  refine ⟨1+1/δ,fun ε he => ?_⟩
  obtain ⟨X,hx,Y,hy⟩ := ha.capped hδ he
  let D : Multiplier J J := ⟨X,1+1/δ,by positivity,hy.mono fun _ hi => hi.1⟩
  exact ⟨D,hx,rfl,Y,hy.mono fun _ hi => hi.2⟩

theorem insert_capped (ha : F.Approximates n (fun i => (q i).mat (d i)))
    {δ : ℝ} (hδ : 0 < δ) (hn : Tendsto n U atTop)
    (S : Generator I J n) (T : Generator K J n)
    {M : Submodule ℝ (Space (Mats I K))} (hm : IsClosed (M : Set (Space (Mats I K))))
    (hs : ∀ D : Multiplier J J, D.T ∈ F.carrier →
      project n (image (S.middle T D)) ∈ M) :
    project n (image (S.middle T (cap q d hδ))) ∈ M :=
  (ha.adherent hδ).insert hn S T hm hs

end Coeff
end Subthree.Frob
