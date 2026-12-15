import Subthree.RootedSchedule

/-! Countable simultaneous scalar limits with arbitrary extra row information. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells
variable {P Q L : Level W} {t : Q.Label → P.Label} {a b c d M N ε : ℝ}

variable {ι κ : Type} [Countable ι] [Countable κ]

omit [∀ i, Fintype (W i)] in
theorem sequence (V : ι → Level W → ℝ) (h : ∀ j, Tendsto (V j) atTop (𝓝 0))
    (q : κ → Level W) :
    ∃ p : ℕ → Level W, Monotone p ∧
      (∀ k, ∀ᶠ n in atTop, q k ≤ p n) ∧
      ∀ s : ℕ → Level W, (∀ᶠ n in atTop, p n ≤ s n) →
        ∀ j, Tendsto (fun n => V j (s n)) atTop (𝓝 0) := by
  let U : (ι × ℕ) ⊕ κ → Level W → Prop :=
    Sum.elim (fun j P => dist (V j.1 P) 0 < Ultra.allowance j.2) (fun k P => q k ≤ P)
  have hu (a) : ∀ᶠ P in atTop, U a P := by
    cases a with
    | inl j => exact (Metric.tendsto_nhds.mp (h j.1) _ (allowance_pos j.2))
    | inr k => exact eventually_ge_atTop (q k)
  obtain ⟨p,hp,ht⟩ := scheduled U hu
  refine ⟨p,hp,fun k => (ht (.inr k)).mono fun n hn => hn _ le_rfl,?_⟩
  intro s hs j
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨m,hm⟩ := (allowance_limit.eventually (gt_mem_nhds he)).exists
  filter_upwards [hs,ht (.inl (j,m))] with n hn h₁
  exact lt_trans (h₁ _ hn) hm

end Subthree.Frob.Tensor.Rooted
