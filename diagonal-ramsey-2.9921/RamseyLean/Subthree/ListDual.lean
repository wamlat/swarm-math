import Subthree.ListFourth

/-! One maximizing contraction supplies the same frame at every positive threshold. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {x y : W → Vec I} {n m k : ℕ} {K₁ K₂ C D : ℝ}

lemma list_dual [DecidableEq J] (μ : Weights W) (x : W → Vec I)
    (Y : Matrix W J ℝ) (n k : ℕ) (C : ℝ) :
    ∃ (L : Type) (_ : Fintype L) (X : L → Vec (Bool → I)),
      Padded.Form μ Y n k C → Frame X ∧ Fintype.card L ≤ k*n^2 ∧
      ∀ δ : ℝ, 0 < δ → (n:ℝ)⁻¹ * nuclear ((features μ x x)ᵀ * Y) ≤
        δ * k + (δ^3)⁻¹ * ((n:ℝ)⁻¹ * μ.mean (fun w =>
          ∑ l, ⟪X l,word (fun _ : Bool => x w)⟫^4)) := by
  by_cases h : Padded.Form μ Y n k C
  · obtain ⟨L,_,e,f,hf,rfl⟩ := h
    obtain ⟨Z,hz,he⟩ := (nuclear_dual ((features μ x x)ᵀ * (rows μ f * Padded.slot e))).1
    let D := Padded.slot e * Zᵀ
    have hd : Op D 1 := by
      intro K _ V
      simpa only [one_mul] using Op.trans (Padded.slot_bound e) zero_le_one
        (Op.transpose hz zero_le_one) V
    refine ⟨L,‹_›,testRows D,fun _ => ⟨testRows_frame hd,hf.size,?_⟩⟩
    intro δ hδ
    rw [← he,← Matrix.mul_assoc,move_right,
      show Z * (Padded.slot e)ᵀ = Dᵀ by simp [D],dual_test]
    exact list_fourth hf (fun w l => ⟪testRows D l,word (fun _ : Bool => x w)⟫) hδ
  exact ⟨Unit,inferInstance,fun _ => 0,fun hh => (h hh).elim⟩

end Quad
end Subthree.Frob
