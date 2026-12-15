import Subthree.GraphMiddle

/-! Transfer a uniform estimate on small subcollections to an arbitrary finite collection. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

variable {A : K → Matrix J I ℝ}

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

variable {F : Matrix I I ℝ} {G : Matrix J J ℝ}

variable {m : ℕ} {L₁ : Fin m → Matrix I I ℝ} {L₂ : Fin m → Matrix J J ℝ}

variable {v v' : Fin m → W → Vec I} {e e' : Fin m → W → Vec J}

variable {y' : W → Vec J}

variable {H : ℝ} {N : Matrix W W ℝ} {Z : Matrix W I ℝ}

namespace Middle
variable {A : Matrix (I × J) K ℝ} {R₀ S₀ : Matrix K K ℝ}
  {P' : Matrix I I ℝ} {Q' : Matrix J J ℝ}
  {h κ σ ζ : ℝ} {t : Finset L} {k : ℕ}

omit [Fintype L] in
lemma subset_budget (s : Finset L) (hk : 0 < k) (hb : 0 ≤ B) (f : L → ℝ)
    (hu : ∀ t ⊆ s, t.card ≤ k → ∑ i ∈ t, f i ≤ B) :
    ∑ i ∈ s, f i ≤ (1+(s.card:ℝ)/k)*B := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases le_or_gt s.card k with h|h
    · apply (hu s (Subset.refl _) h).trans
      rw [add_mul,one_mul]
      exact le_add_of_nonneg_right (by positivity)
    obtain ⟨t,ht,he⟩ := exists_subset_card_eq h.le
    have hl : s \ t ⊂ s := by
      refine ⟨sdiff_subset,?_⟩
      obtain ⟨i,hi⟩ := card_pos.mp (hk.trans_eq he.symm)
      exact fun h => (mem_sdiff.mp (h (ht hi))).2 hi
    have h₁ := ih _ hl fun u h₁ => hu u (h₁.trans sdiff_subset)
    have h₂ := hu t ht he.le
    have hh := add_le_add h₁ h₂
    rw [sum_sdiff ht,card_sdiff_of_subset ht,he,Nat.cast_sub h.le] at hh
    apply hh.trans_eq
    have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    field_simp
    ring


end Middle

end Localize

end Residual

end Subthree.Frob
