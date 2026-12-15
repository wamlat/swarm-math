import Subthree.TransferClosure

/-! A uniform set of rectangular estimates sufficient to carry every regular array into the closed quadratic span. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Quad
open Overlaps Tensor

variable {V W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {x y : ∀ i, W i → Vec (I i)}

open Subthree.Frob.Quad.Partition Ent.Normal
variable {ν : ∀ i, Weights (V i)} {R : ∀ i, W i → V i → ℝ}
  {r : ℕ → ℝ} {u δ c p a H D B C ε : ℝ} {k l : ℕ}
  {z : ∀ i, V i → Vec (I i)}
  {X : Seq (Mats V (IJ I))} {M : Multiplier W V}

structure Movement (μ : ∀ i, Weights (W i)) (ν : ∀ i, Weights (V i))
    (R : ∀ i, W i → V i → ℝ) (n : ℕ → ℕ) : Prop where
  estimates : ∃ p D a H : ℝ, 0 < p ∧ 0 < a ∧ 1 ≤ H ∧
    ∀ᶠ i in U, ∃ r : ℝ, 0 < r ∧ r ≤ D*n i ∧
      Weighted.ExpRows (μ i) (Weighted.gram (ν i) (R i) r) a H ∧
      Weighted.Op (μ i) (ν i) (R i) p
  response : ∀ A B : ℝ, 1 ≤ A → ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℝ, 0 < t →
    ∀ᶠ i in U, ∀ {I : Type} [Fintype I] [DecidableEq I] {y : V i → Vec I},
      Fit (ν i) y (n i) A B → Near (ν i) (Weighted.flip (R i)) (μ i) y c (t^2)

variable [∀ i, DecidableEq (I i)] {A : ℝ}

theorem Movement.regular (h : Movement μ ν R n) (hn : Tendsto n U atTop)
    (hm : ∀ᶠ i in U, M.T i = encode (μ i) (ν i) (R i))
    (hx : ∀ᶠ i in U, X.val i = features (ν i) (z i) (z i))
    (ha : 1 ≤ A) (hb : 0 ≤ B)
    (hz : ∀ᶠ i in U, Fit (ν i) (z i) (n i) A B ∧ Occupies (z i) (n i) k) :
    (M.left (IJ I)).lift (image X) ∈ Support.span (family μ I n) := by
  classical
  apply of_approximation (k := k) hn hm hx
  intro ε he
  obtain ⟨p,D,a,H,hp,ha',hH,hs⟩ := h.estimates
  obtain ⟨c,hc,hu⟩ := h.response A B ha
  obtain ⟨l,C,t,ht,hf⟩ := transfer D hp ha' hH hb hc he
  refine ⟨l,C,?_⟩
  filter_upwards [hn.eventually hf,hz,hs,hu t ht] with i hi h₁ h₂ h₃
  obtain ⟨r,hr,hd,ht',ho⟩ := h₂
  exact hi hr hd ht' ho h₁.1 h₁.2 (h₃ h₁.1)

end Quad
end Subthree.Frob
