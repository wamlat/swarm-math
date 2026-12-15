import Subthree.RowBounds

/-! Restrict both estimates to the very same set of rows. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Tails
open Overlaps.Cert (Arm)
variable {V W : Type} [Fintype V] [Fintype W] {p r u δ c : ℝ} {n : ℕ} {ρ : Weights V}
  {A : Arm V p r} {μ : Weights V} {x : V → ℝ}

def K (u δ c : ℝ) := 4*(1+C u δ/c) + 2*driftCost u δ

structure Restricted (rowLaw : Weights W) (ν : Weights V) (L : W → V → ℝ) (u δ c : ℝ) : Prop where
  param : 0 < c
  const : 0 < C u δ
  cost : 0 < K u δ c
  centred : ∀ i, ν.mean (L i) = 0
  exponential : ∀ ρ, AC ρ ν →
    rowLaw.mean (fun i => exp ((c/2)*ρ.mean (L i)-B u δ ρ ν)) ≤ 3
  transpose : ∀ ρ, AC ρ ν →
    rowLaw.mean (fun i => |ρ.mean (L i)|) ≤ K u δ c * (1+KL ρ ν)

variable {G : V → Prop} [DecidablePred G] {hk : 0 < μ.kept G}

lemma restrict_half (half : 1/2 ≤ μ.kept G) {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (μ.restrict G hk).mean (fun i => f i.val) ≤ 2*μ.mean f := by
  have hv := (μ.restrict G hk).mean_nonneg (fun i => hf i.val)
  linarith only [μ.restrict_mean G hk f hf,mul_le_mul_of_nonneg_right half hv]

lemma restrict_power (h : Response A μ ρ n u δ x) (half : 1/2 ≤ μ.kept G) :
    (μ.restrict G hk).mean (fun i => (x i.val)^n) ≤ 2 := by
  have hn : μ.mean (fun i => |(x i)^n|) = μ.mean (fun i => (x i)^n) :=
    eq_mean _ (fun i hi => abs_of_nonneg (pow_nonneg (h.nonneg i hi) _))
  apply ((μ.restrict G hk).mean_mono (g := fun i => |(x i.val)^n|) (fun i => le_abs_self _)).trans
  apply (restrict_half half (f := fun i => |(x i)^n|) (fun i => abs_nonneg _)).trans
  rw [hn]
  linarith only [h.moment]

lemma restrict_l1 (h : Response A μ ρ n u δ x) (hr : AC ρ A.ν)
    (half : 1/2 ≤ μ.kept G) (hc : 0 < c) (hs : c ≤ A.β) (hC : 0 < C u δ) :
    (μ.restrict G hk).mean (fun i => |F A n ρ i.val|) ≤ K u δ c * (1+KL ρ A.ν) := by
  have he := nonneg hr
  have hB : 0 ≤ B u δ ρ A.ν := by unfold B; positivity
  apply (restrict_half half (f := fun i => |F A n ρ i|) fun i => abs_nonneg _).trans
  apply (mul_le_mul_of_nonneg_left (l1 h hB) (by norm_num : (0:ℝ) ≤ 2)).trans
  have hh := div_le_div_of_nonneg_left hB hc hs
  unfold K
  unfold B at hh ⊢
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh,he]

lemma restrict (hu : 0 < u) (hd : 0 < δ) (hc : 0 < c) (hs : c ≤ A.β)
    (half : 1/2 ≤ μ.kept G)
    (good : ∀ i : Subtype G, 0 < μ.mass i.val ∧ |A.ratio i.val-1| ≤ 1)
    (hh : ∀ ρ, AC ρ A.ν → ∃ x, Response A μ ρ n u δ x) :
    Restricted (μ.restrict G hk) A.ν (fun i => Matrix.L A n i.val) u δ c := by
  have hC := Cp hu hd
  have hK : 0 < K u δ c := by unfold K; have := Dp hu hd; positivity
  refine ⟨hc,hC,hK,fun i => Matrix.centred _ _ _,?_,?_⟩
  · intro ρ hr
    obtain ⟨x,h⟩ := hh ρ hr
    have he := nonneg hr
    have hB : 0 ≤ B u δ ρ A.ν := by unfold B; positivity
    apply ((μ.restrict G hk).mean_mono (g := fun i => 1+(x i.val)^n) ?_).trans
    · rw [Weights.mean_add,Weights.mean_const]
      linarith only [restrict_power (hk := hk) h half]
    intro i
    obtain ⟨hi,hg⟩ := good i
    apply point h hB hi (by positivity)
    have hb := (abs_le.mp hg).2
    have hβ := (div_le_iff₀ (h.active _ hi)).mp (show A.β/A.Δ i.val ≤ 2 by
      unfold Arm.ratio at hb; linarith)
    linarith only [hβ,hs]
  · intro ρ hr
    obtain ⟨x,h⟩ := hh ρ hr
    exact restrict_l1 h hr half hc hs hC

end Subthree.Ent

