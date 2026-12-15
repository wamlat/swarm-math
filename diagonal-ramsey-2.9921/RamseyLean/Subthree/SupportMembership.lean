import Subthree.SupportMultiplier

/-! Pass from generators to their closed span on the left of
the capped product. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

variable [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]

namespace Support
variable {A : Generator I J n} (S : Support A)

variable {F : Coeff J} {M : Submodule ℝ (Space (Mats I I))}
    {G : Set (Generator I J n)}

def TraceCondition (A : Generator I J n) (F : Coeff J) :=
  F.Approximates n (fun i => (n i:ℝ) • gram A.T i)

def Insertions (A : Generator I J n) (F : Coeff J) (G : Set (Generator I J n))
    (M : Submodule ℝ (Space (Mats I I))) :=
  ∀ B ∈ G, ∀ D : Multiplier J J, D.T ∈ F.carrier → project n (image (B.middle A D)) ∈ M

def span (G : Set (Generator I J n)) : Submodule ℝ (Space (Mats I J)) :=
  (Submodule.span ℝ (Generator.elem '' G)).topologicalClosure

omit [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)] in
lemma in_span {B : Generator I J n} (hb : B ∈ G) : B.elem ∈ span G :=
  (Submodule.span ℝ (Generator.elem '' G)).le_topologicalClosure
    (Submodule.subset_span ⟨B,hb,rfl⟩)

theorem of_member (ha : TraceCondition A F) (hi : Insertions A F G M)
    (hm : IsClosed (M : Set (Space (Mats I I)))) {B : Generator I J n} (hb : B ∈ G)
    (m : ℕ) : project n (((S.back m).right I).lift B.elem) ∈ M := by
  rw [S.middle_eq]
  have he : (fun i => (spec (A := A) i).q.mat (spec (A := A) i).e) =
      (fun i => (n i:ℝ) • gram A.T i) := funext fun _ => Spectrum.col _
  unfold TraceCondition at ha
  rw [← he] at ha
  exact Coeff.insert_capped ha (step_pos m) S.grows B A hm (hi B hb)

theorem of_span (ha : TraceCondition A F) (hi : Insertions A F G M)
    (hm : IsClosed (M : Set (Space (Mats I I)))) {x : Space (Mats I J)}
    (hx : x ∈ span G) (m : ℕ) :
    project n (((S.back m).right I).lift x) ∈ M := by
  let L := (project n).comp ((S.back m).right I).lift
  have hs : span G ≤ M.comap L.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨B,hb,rfl⟩
      exact S.of_member ha hi hm hb m
    exact hm.preimage L.continuous
  exact hs hx

end Support
end Subthree.Frob
