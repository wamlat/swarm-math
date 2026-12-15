import Subthree.LossSurrogate

/-! Every intersection of deleted sets is bounded by one approximating joint frequency and two single-position errors. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {f g : W → I → ℝ} {L : W → V → ℝ}
  {a : I → Finset V} {n k m r : ℕ} {C D B b δ η d H : ℝ}
  {G : I → I → Prop} {u : V → I → ℝ} {w : W × W}

def highList (δ : ℝ) (u : V → I → ℝ) (y : V) (l : I) := highBit δ (u y l)

def charge (ν : Weights V) (n : ℕ) (δ : ℝ) (v u : V → I → ℝ) (l : I) :=
  (n:ℝ) * ν.mean (fun y => surcharge δ * (v y l - u y l)^2)

omit [Fintype I] in
lemma charge_nn (ν : Weights V) (n : ℕ) (δ : ℝ) (v u : V → I → ℝ) (l : I) :
    0 ≤ charge ν n δ v u l :=
  mul_nonneg (Nat.cast_nonneg _) (ν.mean_nonneg fun _ =>
    mul_nonneg (surcharge_nn _) (sq_nonneg _))

omit [Fintype I] in
lemma shared_charge (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (g : W → I → ℝ)
    (hd : 0 < δ) (n : ℕ) (u : V → I → ℝ) (l q : I) :
    sharedMass ν (highColumns μ L g δ) n l q ≤
      joint ν n (highList δ u) (highList δ u) l q +
        charge ν n δ (signal μ L g) u l + charge ν n δ (signal μ L g) u q := by
  rw [sharedMass,ES.mass_mean,joint,charge,charge,← mul_add,← mul_add,
    ← Weights.mean_add,← Weights.mean_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Weights.mean_mono
  intro y
  split
  next h =>
    obtain ⟨hl,hq⟩ := mem_inter.mp h
    exact highBit_pair hd ((mem_high ..).mp hl) ((mem_high ..).mp hq) _ _
  exact add_nonneg (add_nonneg (mul_nonneg (highBit_nn _ _) (highBit_nn _ _))
    (mul_nonneg (surcharge_nn _) (sq_nonneg _))) (mul_nonneg (surcharge_nn _) (sq_nonneg _))

end Subthree.Labels
