import Subthree.FrameBound

/-! The normalized fourth tensor sum annihilates the closed span of all pairings on eight slots. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Quad
open Overlaps Tensor

variable {V W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {x y : ∀ i, W i → Vec (I i)}

variable {X : ∀ i, L i → Vec (Bool → I i)} {k : ℕ}

lemma Family.frame_perp (hx : Family μ n x) (hn : Tendsto n U atTop)
    (h : SmallFrame n X k) :
    image (h.sectionSum hn) ∈ (pairs hx.moments Eight)ᗮ := by
  apply pairs_perp
  rintro _ ⟨D,_,_,e,f,rfl⟩
  let d : D := (e.symm (false,p₀)).2
  rw [real_inner_comm,pairedVector,assemble_split _ _ d]
  exact h.orthogonal hn _ _ _ ((hx.diffuse hn).pair hx.moments Fintype.card_bool (f d))

theorem Family.eighth (hx : Family μ n x) (hn : Tendsto n U atTop)
    (h : SmallFrame n X k) :
    Tendsto (fun i => (n i:ℝ)⁻¹ * (μ i).mean fun w =>
      ∑ l, ⟪X i l,word (fun _ : Bool => x i w)⟫^4) U (𝓝 0) := by
  have he := (Submodule.mem_orthogonal' _ _).mp (hx.frame_perp hn h) _
    (hx.pairings hn Eight (Mask.unit W))
  have ht := (hx.moments.rows Eight).test (h.sectionSum hn) (Mask.unit W)
  change Tendsto _ U (𝓝 ⟪image (h.sectionSum hn),image (mass Eight hx.moments (Mask.unit W))⟫) at ht
  rw [he] at ht
  apply ht.congr'
  refine Eventually.of_forall fun i => ?_
  change (μ i).mean (fun w => 1 * ⟪fourthSum (n i) (X i),word (fun _ : Eight => x i w)⟫) = _
  have hu (l : L i) (w : W i) :
      ⟪Tensor.copies (Equiv.refl Eight) (X i l),word (fun _ : Eight => x i w)⟫ =
      ⟪X i l,word (fun _ : Bool => x i w)⟫^4 := by
    rw [copies_test _ _ (fun _ : Bool => x i w) _ (fun _ _ => rfl)]
    simp [Four]
  simp only [fourthSum,real_inner_smul_left,sum_inner,one_mul,hu,Weights.mean,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Quad
end Subthree.Frob
