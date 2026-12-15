import Subthree.MeanTrial

/-! The trace cap for a regular array depends only on its average squared length and the product inequality. -/
noncomputable section
namespace Subthree.Ent.Normal
open Overlaps Real Finset Filter
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {I : Type} [Fintype I] [DecidableEq I]
  {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b t : ℝ}
  {x : W → Vec I} {A K n B ε c δ D H p : ℝ}

theorem mean_test (b p D H B c : ℝ) (ha : 1 ≤ A) (hk : 0 ≤ K)
    (he : 0 < ε) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℝ in atTop,
      ∀ {I W V : Type} [Fintype I] [DecidableEq I] [Fintype W] [Fintype V]
        {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {x : W → Vec I},
        Data μ ν L n b p D H → Quad.Fit μ x n A B → μ.mean (fun i => ‖x i‖^2) ≤ c →
        Pass μ ν L x (b*c) K ε δ := by
  let t := (|fixedCost b p K ε| + 1) / δ
  have ht : 0 < t := by unfold t; positivity
  filter_upwards [(error_limit b K ε t A B D H).eventually (ge_mem_nhds zero_lt_one)]
    with n hn I W V _ _ _ _ μ ν L x h hx hm
  intro S hs k hc
  apply le_of_mul_le_mul_left _ ht
  rw [show t*δ = |fixedCost b p K ε|+1 from div_mul_cancel₀ _ hd.ne']
  exact (mean_trial h.nn h.op h.test hx hm ha hk hs ht.le he hc).trans
    (add_le_add (le_abs_self _) ((h.error hx (zero_le_one.trans ha) K ε t).trans hn))

theorem mean_response (D H B : ℝ) (hb : 0 < b) (hp : 0 < p) {C : ℝ} (hc : 0 ≤ C)
    (hm : 0 < c) (ha : 1 ≤ A) (hd : 0 < δ) :
    ∀ᶠ n : ℝ in atTop,
      ∀ {I W V : Type} [Fintype I] [DecidableEq I] [Fintype W] [Fintype V]
        {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {x : W → Vec I},
        Data μ ν L n b p D H → Signs.Fourth ν μ (Weighted.flip L) C →
          Quad.Fit μ x n A B → μ.mean (fun i => ‖x i‖^2) ≤ c → Near μ L ν x (b*c) δ := by
  have hcap : 0 < b*c := by positivity
  obtain ⟨η,he,hu⟩ := Signs.accuracy p C (A^4) (b*c) hc hp.le hd
  filter_upwards [mean_test b p D H B c ha (inv_nonneg.mpr he.le)
    (by positivity : 0 < η/(1+η)) he] with n hn I W V _ _ _ _ μ ν L x h hf hx hM
  let T (y : V) := (trace_cut (answer_symm μ L x y) hcap).some
  refine ⟨fun y => (T y).P,fun y => (T y).pos,fun y => (T y).trace,?_⟩
  exact hu hf (h.op.adj hp) (D := entriesOf x)
    (fun w => (entries_length x w).trans_le (pow_le_pow_left₀ (norm_nonneg _) (hx.length _) _))
    (fun _ => norm_nonneg _) (cut_bound T) ((hn h hx hM).distance hcap he T)

end Subthree.Ent.Normal
