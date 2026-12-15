import Subthree.CompareTrimmed

/-! The rank hypotheses reduce vanishing to uniform bounds for forms with bounded operators and small internal Gram matrices. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Trim
open Retain Slots
open scoped Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] 
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

  {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]

variable [∀ i, Nonempty (I i)] {S T : Finset A} {z y m : Seq (Tensor.Slots A I)}
  {H₀ ξ τ : ℝ}

def Vanishing (n : ℕ → ℕ) (m : Seq (Tensor.Slots A I)) :=
  ∀ b : ℝ, 0 < b → ∀ δ : ℝ, 0 < δ → ∃ τ : ℝ, 0 < τ ∧
    ∀ᶠ i in U, ∀ y : Vec (A → I i), Form y (n i) b τ → |⟪y,m.val i⟫| ≤ δ*n i

lemma Ranks.approximate (h : Ranks n z m) (hn : Tendsto n U atTop)
    (hm : Vanishing n m) (hh : 0 < H₀)
    (hu : ∀ᶠ i in U, ‖z.val i‖ ≤ H₀ ∧ ‖m.val i‖ ≤ H₀) (hd : 0 < δ) :
    |⟪image z,image m⟫| ≤ scale (steps A) (δ+δ)*H₀ + δ := by
  obtain ⟨a,ha,hp⟩ := h.prepare hn hd hh hu
  let b := cap a (steps A)
  have hb : 0 < b := (hh.trans_le ha).trans_le (cap_ge (hh.trans_le ha) _)
  obtain ⟨τ,ht,hv⟩ := hm b hb δ hd
  let ε := min δ (τ/(b*2^steps A))
  have he : 0 < ε := by unfold ε; positivity
  have hl : b*scale (steps A) ε ≤ τ := by
    rw [scale,← mul_assoc,← le_div_iff₀' (by positivity)]
    exact min_le_right _ _
  apply le_of_tendsto (image_inner z m).abs
  filter_upwards [hp ε he,hv] with i hi hs
  exact compare_trimmed hi.power hh hi (min_le_left _ _)
    (fun y hy => hs y (hy.relax hl hi.power.le))

theorem Ranks.vanish (h : Ranks n z m) (hn : Tendsto n U atTop) (hm : Vanishing n m) :
    ⟪image z,image m⟫ = 0 := by
  obtain ⟨H,hH,hu⟩ := common_size z m
  have hi : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := (((hi.add hi).const_mul ((2:ℝ)^steps A)).mul_const H).add hi
  rw [add_zero,add_zero,mul_zero,zero_mul] at ht
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with δ hd
  exact h.approximate hn hm hH hu hd

end Trim

end Residual

end Subthree.Frob
