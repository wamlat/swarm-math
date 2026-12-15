import Subthree.MiddleProduct

/-! Test membership in a closed row space by orthogonality and
pass from a coefficient algebra to the approximated multiplier. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

variable [∀ i, DecidableEq (J i)]

namespace Coeff

def Adherent (F : Coeff J) (n : ℕ → ℕ) (E : Multiplier J J) :=
  ∃ C : ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ D : Multiplier J J, D.T ∈ F.carrier ∧ D.C = C ∧
      ∃ Y : ∀ i, Mats J J i, ∀ᶠ i in U, Op (D.T i-Y i) ε ∧
        ‖Y i-E.T i‖ ≤ ε*(n i:ℝ)

variable {F : Coeff J} {E : Multiplier J J}

lemma Adherent.sequence (h : F.Adherent n E) (hn : Tendsto n U atTop)
    (S : Generator I J n) (T : Generator K J n) :
    ∃ (D : ℕ → Multiplier J J) (c : ℝ),
      (∀ m, (D m).T ∈ F.carrier) ∧ (∀ m, ‖image (S.middle T (D m))‖ ≤ c) ∧
      TraceApprox n (fun m => S.middle T (D m)) (S.middle T E) := by
  obtain ⟨C,hc⟩ := h
  choose D hd he Y hy using fun m => hc _ (allowance_pos m)
  refine ⟨D,C*√(S.C*T.C),hd,?_,?_⟩
  · intro m
    exact (S.middle_bound T _).trans_eq (by rw [he])
  have ht := allowance_limit.mul_const (S.C*T.C + √(S.C*T.C))
  rw [zero_mul] at ht
  refine ⟨_,ht,fun m => ?_⟩
  filter_upwards [S.middle_difference T (D m) E (Y m) (allowance_pos m).le (hy m),
    hn.eventually (eventually_gt_atTop (0:ℕ))] with i hi hp
  exact (div_le_iff₀ (by positivity : (0:ℝ) < n i)).mpr hi

theorem Adherent.insert (h : F.Adherent n E) (hn : Tendsto n U atTop)
    (S : Generator I J n) (T : Generator K J n)
    {M : Submodule ℝ (Space (Mats I K))} (hm : IsClosed (M : Set (Space (Mats I K))))
    (hs : ∀ D : Multiplier J J, D.T ∈ F.carrier →
      project n (image (S.middle T D)) ∈ M) :
    project n (image (S.middle T E)) ∈ M := by
  obtain ⟨D,c,hd,hb,ht⟩ := h.sequence hn S T
  have hc : Mᗮᗮ = M := by
    rw [Submodule.orthogonal_orthogonal_eq_closure]
    exact le_antisymm (M.topologicalClosure_minimal le_rfl hm) M.le_topologicalClosure
  rw [← hc,Submodule.mem_orthogonal']
  intro w hw
  apply tendsto_nhds_unique (ht.weak hb w)
  exact (tendsto_const_nhds (x := (0:ℝ))).congr' (Eventually.of_forall fun m =>
    ((Submodule.mem_orthogonal _ _).mp hw _ (hs (D m) (hd m))).symm)

end Coeff
end Subthree.Frob
