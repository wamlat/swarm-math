import Subthree.LossChargeCost

/-! Pointwise comparison of the largest scaled intersection to the pair sum and the two error charges. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {f g : W → I → ℝ} {L : W → V → ℝ}
  {a : I → Finset V} {n k m r : ℕ} {C D B b δ η d H : ℝ}
  {G : I → I → Prop} {u : V → I → ℝ} {w : W × W}

def maxShared (ν : Weights V) (f g : W → I → ℝ) (a : I → Finset V)
    (n : ℕ) (G : I → I → Prop) (w : W × W) :=
  collision ν a n G (matchSet f g w)

lemma maxShared_le (hf : Family μ f n k C) (hg : Family μ g n m D)
    (hu : Family ν (highList δ u) n r H) (hd : 0 < δ) (L : W → V → ℝ)
    (G : I → I → Prop) (w : W × W) :
    maxShared ν f g (highColumns μ L g δ) n G w ≤
      pairPaid f g G (joint ν n (highList δ u) (highList δ u)) w +
      2 * paid f g (charge ν n δ (signal μ L g) u) w := by
  have hm := fun l q => (hu.joint_bound hu l q).1
  have hc := charge_nn ν n δ (signal μ L g) u
  rw [two_mul,← add_assoc]
  have hv := paid_nn hf hg hc w
  apply collision_le (add_nonneg (add_nonneg (pairPaid_nn hf hg hm G w) hv) hv)
  intro l hl q hq hp
  exact (shared_charge μ ν L g hd n u l q).trans (add_le_add
    (add_le_add (pairPaid_le hf hg hm hl hq hp) (paid_le hf hg hc hl))
    (paid_le hf hg hc hq))

end Subthree.Labels
