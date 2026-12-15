import Subthree.PivotAction

/-! The vanishing test estimate is stable under products with an independent factor of bounded moments. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Pivot
open Retain
variable {W V : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {x z : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
  {X Y : ∀ i, Matrix (I i) (J i) ℝ} {Z : ∀ i, Matrix (J i) (K i) ℝ}
  {B C M ε δ a b : ℝ}

lemma Columns.add (h : Columns μ n x) (g : Columns μ n z) :
    Columns μ n (fun i w => x i w + z i w) := by
  simp only [Columns,analysis_add]
  exact Invisible.add h g

lemma Columns.sub (h : Columns μ n x) (g : Columns μ n z) :
    Columns μ n (fun i w => x i w - z i w) := by
  simp only [Columns,analysis_sub]
  exact Invisible.sub h g

lemma Columns.zero (μ : ∀ i, Weights (W i)) (n : ℕ → ℕ) (I : ℕ → Type)
    [∀ i, Fintype (I i)] : Columns μ n (fun i _ => (0 : Vec (I i))) := by
  apply Invisible.of_norm
  simp [analysis,rows,show ∀ i, (Matrix.of (fun (_ : W i) (_ : I i) => (0:ℝ))) = 0
    from fun _ => rfl]

lemma Columns.pair (h : Columns μ n x) (e : ∀ i, I i × J i ≃ L i)
    (hx : MomentBound μ x 4) (hy : MomentBound μ y 8) :
    Columns μ n (fun i => paired (e i) (x i) (y i)) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  intro ε he
  have hp : 0 < ε/4 := by positivity
  have ht := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) (α := ℝ)).const_div_atTop (a+b)
  obtain ⟨B,hB,hq⟩ := ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds hp))).exists
  have hh : 0 < ε/4/B^2 := by positivity
  filter_upwards [h _ hh,ha,hb] with i h1 h2 h3
  intro _ _ D hd hn
  apply (column_test (y := y i) h1 (e i) hB ((le_abs_self _).trans h2)
    ((le_abs_self _).trans h3) D hd hn).trans
  rw [mul_div_cancel₀ _ (by positivity : B^2 ≠ 0)]
  linarith only [hq]

lemma Columns.pair_left (h : Columns μ n y) (e : ∀ i, I i × J i ≃ L i)
    (hx : MomentBound μ x 8) (hy : MomentBound μ y 4) :
    Columns μ n (fun i => paired (e i) (x i) (y i)) := by
  have ht := h.pair (fun i => (Equiv.prodComm _ _).trans (e i)) hy hx
  exact (show (fun i => paired (e i) (x i) (y i)) =
    (fun i => paired ((Equiv.prodComm _ _).trans (e i)) (y i) (x i)) from
    funext fun i => paired_swap _ _ _) ▸ ht


end Pivot

end Residual

end Subthree.Frob
