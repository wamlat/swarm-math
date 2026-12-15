import Subthree.SampleInfimum

/-! A near minimizer gives a bounded test with small four-cycle average and correlation at least the infimal cost up to a small error. -/
noncomputable section
namespace Subthree.Frob.Tables
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Labels.Samples Cells
open Frob.Residual.Retain.Chaos (clipped clipped_mem)
open scoped Topology Classical
variable {W V L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)] [∀ i, Fintype (L i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {K : ∀ i, W i → V i → ℝ} {M a b ε : ℝ}

def near (μ : ∀ i, Weights (W i)) (ν : ∀ i, Weights (V i))
    (K : ∀ i, W i → V i → ℝ) (M b a : ℝ) (i : ℕ) (T : W i → V i → ℝ) :=
  (∀ x y, |T x y| ≤ M) ∧ box (μ i) (ν i) T ≤ M^3 * (a * (2+1^2)) ∧
    b-a^2 ≤ bracket (μ i) (ν i) T (K i) + a*(2+M^2)

lemma approximate (hM : 0 ≤ M) (hb : ∀ P : Table W V M, b ≤ limit (cost μ ν K P))
    (ha : 0 < a) (P : Table W V M) (hp : limit (cost μ ν K P) < b+a^2) :
    ∀ᶠ i in U, ∃ T, near μ ν K M b a i T := by
  have hl (Q : Table W V M) : ∀ᶠ i in U, b-a^2 ≤ cost μ ν K Q i :=
    (cost_tendsto μ ν K hM Q).eventually (le_mem_nhds
      ((sub_lt_self _ (pow_pos ha 2)).trans_le (hb Q)))
  choose p q hs using fun i => choose_signs (μ i) (ν i) hM (K i) (P.mem i)
  filter_upwards [hl P,hl (P.expand hM a p q),hl (P.shrink hM a),
    (cost_tendsto μ ν K hM P).eventually (ge_mem_nhds hp)] with i hi he hr hu
  exact ⟨capped M (K i) - P.val i,
    residual_range (fun _ _ => clipped_mem hM _) (P.mem i),
    signs_bound hM (K i) (hs i) ha hu he,
    hi.trans (shrink_bound hM (K i) (P.mem i) ha hu hr)⟩

end Subthree.Frob.Tables
