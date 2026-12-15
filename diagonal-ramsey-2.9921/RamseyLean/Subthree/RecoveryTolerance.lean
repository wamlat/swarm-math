import Subthree.RecoveryLimit

/-! Ultrafilter diagonal selection yields a single positive tolerance uniform in the finite projection. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Cells
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K W V : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {p q i : ℕ} {n : ℕ → ℕ} {C b ε δ : ℝ}
  {x : ∀ i, W i → Vec (K i)} {Z : Event W → Seq (Cols K)} {L : ℕ → Level W}
variable {D : RowOp W n} {G : Set (Generator W I n)} {E : Projector W} {T : Generator W I n}

def Adequate (T : Generator W I n) (D : RowOp W n) (ε b : ℝ) (i : ℕ) :=
  ∀ P : Matrix (W i) (W i) ℝ, IsProj P →
    ‖P * T.vector.val i - T.vector.val i‖^2 ≤ b →
      ‖D.rep.val i - D.rep.val i * P‖ < ε

theorem tolerance (he : 0 < ε)
    (h : ∀ E : Projector W, E.left I T.elem = T.elem → ‖D.elem-E.right W D.elem‖ ≤ ε/2) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in U, Adequate T D ε b i := by
  by_contra! hc
  let Y (i : ℕ) := {P : Matrix (W i) (W i) ℝ // IsProj P}
  have h0 : ∀ i, Nonempty (Y i) := fun _ =>
    ⟨0,⟨Matrix.transpose_zero,Matrix.zero_mul _⟩⟩
  let t := fun m : ℕ => 1 / ((m:ℝ)+1)
  have hv (m : ℕ) : ∀ᶠ i in U, ¬ Adequate T D ε (t m) i :=
    hc (t m) (by unfold t; positivity)
  obtain ⟨k,hk,_,hh⟩ := Ultra.select (fun m i => ¬ Adequate T D ε (t m) i) hv
  have hx : ∀ᶠ i in U, ∃ q : Y i,
      ‖q.val * T.vector.val i - T.vector.val i‖^2 ≤ t (k i) ∧
        ε ≤ ‖D.rep.val i - D.rep.val i * q.val‖ := by
    filter_upwards [hh] with i hi
    unfold Adequate at hi
    push Not at hi
    obtain ⟨P,hp,hu,hw⟩ := hi
    exact ⟨⟨P,hp⟩,hu,hw⟩
  obtain ⟨q,hq⟩ := Ultra.witnesses hx
  let E : Projector W := ⟨fun i => (q i).val,fun i => (q i).property⟩
  have hl : Tendsto (fun i => t (k i)) U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hk
  have hn := h E (fixes_of_small T E hl (hq.mono fun _ hi => hi.1))
  exact (hn.trans_lt (half_lt_self he)).not_ge
    (ge_of_tendsto (right_limit D E) (hq.mono fun _ hi => hi.2))

end Subthree.Frob.Residual.Retain
