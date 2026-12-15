import Subthree.FittedEncoding

/-! Directional variance and second moments for the completed table follow from the retained bounds on every row. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

open Tensor Coupling Overlaps Observe Residual

variable {A W I J K : Type} [Fintype A] [DecidableEq A] [Fintype W] [Fintype I]
  [Nonempty I] [Fintype J] [Fintype K] {μ : Weights W} {t u v : W → Table A I}
  {Z : Matrix J (A → I) ℝ} {B C D S : Finset A} {R T : Finset (Finset A)}
  {a b c d H N L₀ : ℝ} {G F : ℕ → ℝ} {r : ℕ}

variable (h : Initial μ t Z N L₀ a F) (hu : Fitted μ t u Z (allBlocks A) N L₀ d G)

include h hu in
lemma Fitted.prepared (ha : a ≤ H) (hg : G 2 + 1 ≤ H) :
    Prepared μ u Z (L₀/N) H H := by
  have hh := h.nonneg.trans ha
  refine ⟨fun _ hs => (hu.resolved hs).centered,hh,hh,
    div_nonneg (zero_le_one.trans h.scale) h.pos.le,
    fun S hs => Op.weaken (h.operator S hs) ha,?_,?_⟩
  · intro S _
    have hp := (hu.moment S).nonneg 2
    exact (hu.moment S).square.trans (pow_le_pow_left₀ (by positivity) hg 2)
  · intro S hs
    exact (hu.resolved (cut_left hs)).variance
      (Finset.ssubset_iff_subset_ne.mp (mem_cuts.mp hs).2).2

lemma single_change (he : single μ t Z S ≤ a*N/L₀)
    (hc : displacement μ t u Z S ≤ d*N/L₀) :
    single μ u Z S ≤ 2*(a+d)*N/L₀ := by
  have hh := energy_add_div he hc
  simp only [Matrix.mul_sub,add_sub_cancel] at hh
  exact hh

lemma finish_change (μ : Weights W) (Z : Matrix J (A → I) ℝ) (t u : W → Table A I) :
    energy μ (fun i => finish Z (t i) - finish Z (u i)) = displacement μ t u Z univ := by
  unfold displacement energy
  apply congrArg μ.mean
  funext i
  rw [norm_sub_rev,finish,finish,← Matrix.mul_sub,output_norm]
  rfl

end Slots

end Subthree.Frob
