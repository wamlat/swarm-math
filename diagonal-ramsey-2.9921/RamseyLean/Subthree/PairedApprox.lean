import Subthree.OrthogonalReplacement

/-! Simultaneous approximation for two orthogonal spaces, with
exact annihilation of the projectors at each finite index. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

lemma Projector.action_eq {E : Projector I} {x : Seq (Mats I I)}
    (hx : E.Represents n x) (D : RowOp I n) :
    E.right I D.elem = (D.left I).lift (image x) := by
  rw [RowOp.elem,Projector.right,Maps.lift_image,Maps.lift_image]
  apply congrArg Ultra.image
  apply Ultra.Seq.ext
  intro i
  change ((n i:ℝ)⁻¹ • D.T i) * E.P i = D.T i * x.val i
  rw [hx,Matrix.smul_mul,Matrix.mul_smul]

variable [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]

variable [∀ i, DecidableEq (L i)]
namespace Generator
variable {G : Set (Generator I J n)} {H : Set (Generator I L n)}
  {B : Type} [Fintype B]

theorem Admissible.two_approx (hg : Admissible G) (hh : Admissible H)
    (ho : generated G ≤ (generated H)ᗮ) (D : B → RowOp I n)
    (hd : ∀ j, Preserves (D j) G) (hd' : ∀ j, Preserves (D j) H)
    {ε : ℝ} (he : 0 < ε) :
    ∃ E F : Projector I, (∀ i, E.P i * F.P i = 0) ∧
      ∀ j, ‖target G (D j)-E.right I (D j).elem‖ ≤ ε ∧
           ‖target H (D j)-F.right I (D j).elem‖ ≤ ε := by
  obtain ⟨E,hw,ha⟩ := hg.approx D hd he
  obtain ⟨F,hw',hb⟩ := hh.approx D hd' he
  obtain ⟨x,hx,hm⟩ := hw.member
  obtain ⟨y,hy,hm'⟩ := hw'.member
  have h : ⟪image x,image y⟫ = 0 := (Submodule.mem_orthogonal' _ _).mp (ho hm) _ hm'
  obtain ⟨R,z,hz,hp,hq⟩ := E.replace F hx hy h
  refine ⟨E,R,hp,fun j => ⟨ha j,?_⟩⟩
  rw [Projector.action_eq hz,hq,← Projector.action_eq (E := F) (n := n) hy]
  exact hb j

end Generator
end Subthree.Frob
