import Subthree.BlockDiscount

/-! Singleton exchanges use the small complementary contraction. A larger block supplies the discount itself. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

open Tensor Coupling Overlaps Observe

variable {I J K W V : Type} {x y : A → I}

variable [Fintype A] [Nonempty I]

variable [Fintype I] [Fintype K] {E : ∀ B : Finset A, Matrix (Key B I) K ℝ}
  {w : Finset A → ℝ} {D : Finset A} {i j : A}

variable {t : W → Table A I} {z : W → Vec K} {n : ℕ}

variable [Fintype J] [Fintype W] {μ : Weights W} {Z : Matrix J (A → I) ℝ}
  {c d H N L₀ : ℝ}

def SmallCuts (μ : Weights W) (t : W → Table A I) (Z : Matrix J (A → I) ℝ) (D : Finset A)
    (N L₀ a : ℝ) :=
  ∀ S ∈ cuts univ, (Sᶜ ⊆ D ∨ Sᶜ ⊆ Dᶜ) → single μ t Z S ≤ a*N/L₀

def movePrice (A : Type) [Fintype A] (c d H a : ℝ) :=
  max a (c*d*H) + overhead A c d

lemma Prepared.move_cost (h : Prepared μ t Z b c d)
    (hi : i ∈ D) (hj : j ∉ D) (hl : 1 ≤ L₀) (hn : n*L₀ ≤ N)
    (hb : n*b ≤ 1) (hz : ‖Z‖ ≤ H*N) (hc : SmallCuts μ t Z D N L₀ a) (m : Move D i) :
    (∏ B ∈ m.blocks, discount L₀ B)^2 * multiple μ t Z (covered m.blocks)ᶜ n ≤
      movePrice A c d H a * (n*N)/L₀ := by
  have h₀ := zero_lt_one.trans_le hl
  have hN := (mul_nonneg (Nat.cast_nonneg n) h₀.le).trans hn
  have hr := m.rest hj
  have hp : 0 ≤ multiple μ t Z (covered m.blocks)ᶜ n := energy_nonneg _ _
  by_cases hs : ∀ B ∈ m.blocks, B.card = 1
  · have hu := hc _ hr (by rw [compl_compl]; exact m.singletons hi hs)
    have hv := hu.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left a (c*d*H)) hN) h₀.le)
    exact (mul_le_of_le_one_left hp (prod_bound hl _)).trans
      (h.list_small (cut_left hr) h₀ hn hb hv)
  · push Not at hs
    obtain ⟨B,he,hB⟩ := hs
    have hf := h.list_cost (cut_left hr) hl hn hb hz
    have hu := hf.trans (mul_le_mul_of_nonneg_right
      (add_le_add (le_max_right a (c*d*H)) le_rfl) (mul_nonneg (Nat.cast_nonneg n) hN))
    exact (mul_le_mul (prod_discount hl he hB) hu hp (by positivity)).trans_eq
      (by unfold movePrice; ring)

end Slots

end Subthree.Frob
