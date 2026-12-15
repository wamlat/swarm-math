import Subthree.PairingTheorem

/-! At the first failing order a bounded row weight actually
produces a nonzero primitive remainder after projection onto pairings. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
namespace Tensor

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

open Overlaps
variable {W : ℕ → Type} [∀ i, Fintype (W i)]
  (μ : ∀ i, Weights (W i)) (T : ∀ i, W i → Vec (I i))

variable {μ T} (h : HasMoments μ T)

lemma Primitive.perp_pairs {v : Space (Slots A I)} (hv : Primitive v)
    (ha : 3 ≤ Fintype.card A) : v ∈ (pairs h A)ᗮ := by
  apply pairs_perp
  rintro _ ⟨D,_,_,e,f,rfl⟩
  have hc := Fintype.card_congr e
  rw [Fintype.card_prod,Fintype.card_bool] at hc
  have hd : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  let d := Classical.arbitrary D
  have hr : Fintype.card (Rest d) = Fintype.card D - 1 := by
    simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun b => b = d)
  have : Nonempty (Rest d) := Fintype.card_pos_iff.mp (by omega)
  rw [real_inner_comm,pairedVector,assemble_split e _ d]
  exact hv _ _ _ _ _

theorem first_failure (hd : Diffuse μ T) (ha : 3 ≤ Fintype.card A)
    (hl : NoPrimitive μ T (Fintype.card A - 1)) (hf : ¬Vanish μ (same A T)) :
    ∃ f : Mask W, ∃ p ∈ pairs h A, ∃ v : Space (Slots A I),
      Primitive v ∧ v ≠ 0 ∧ image (mass A h f) = v + p := by
  unfold Vanish at hf
  push Not at hf
  obtain ⟨z,hz,hf⟩ := hf
  obtain ⟨f,hw⟩ := not_forall.mp (mt ((h.rows A).zero_iff z).mpr hf)
  let t := image (mass A h f)
  have hp := (pairs h A).starProjection_apply_mem t
  have hv : Primitive (remainder h t) :=
    primitive_remainder h hd (fun B _ _ hb he => pairings h hd hl hb (by omega)) f
  refine ⟨f,_,hp,remainder h t,hv,?_,(sub_add_cancel _ _).symm⟩
  intro hn
  apply hw
  change ⟪image z,t⟫ = 0
  exact (sub_eq_zero.mp hn).symm ▸ (Submodule.mem_orthogonal' _ _).mp
    (hz.perp_pairs h ha) _ hp

end Tensor
end Subthree.Frob
