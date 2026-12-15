import Subthree.SegmentLimit

/-! A sequential limit theorem for the smoothed finite problems.
The constant in a strict lower bound is preserved because the limiting
minimum is attained by parameters on the same closed segments. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

variable {r s : Range} {n : ℕ} {p : ArrayV n}

structure Controlled (r : Range) (a : Action) : Prop where
  varies : ∀ g : ℝ → ℝ → ℝ, (∀ c ∈ Icc (0:ℝ) r.C, Continuous fun u => g u c) →
    Continuous fun u => a (g u)
  upper : ∀ f : ℝ → ℝ, ∀ M : ℝ, 0 ≤ M → (∀ c ∈ Icc 0 r.C, f c ≤ M) → a f ≤ r.W*M

lemma control_act (hp : p ∈ allowed r n) : Controlled r (act p) := by
  constructor
  · intro g hg
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (hg _ (hp.2.1 i)))
  intro f M hM hf
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp.2.2.2 hM)
  rw [← act_const]
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hf _ (hp.2.1 i)) (hp.1 i))

lemma control_encode (hw : r.L ≤ r.W) {x : Parameters} (hx : x ∈ params r) :
    Controlled r (encode x) := by
  obtain ⟨ha,hb,hc,h⟩ := hx
  constructor
  · intro g hg
    exact (continuous_const.mul (hg 0 ⟨le_rfl,r.cap⟩)).add (continuous_const.mul (hg _ hc))
  intro f M hM hf
  have hm : x.1 + x.2.1 ≤ r.W := by
    rcases h with ⟨he,ht⟩|he
    · rw [he,zero_add]; exact ht.2
    exact he.trans_le hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm hM)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hf 0 ⟨le_rfl,r.cap⟩) ha)
    (mul_le_mul_of_nonneg_left (hf _ hc) hb)

abbrev Objective := Action → Action → ℝ

def Stable (r s : Range) (F : ℕ → Objective) (G : Objective) :=
  ∀ (i : ℕ → ℕ), Tendsto i atTop atTop → ∀ (u v : ℕ → Action) (a b : Action),
    (∀ j, Controlled r (u j)) → (∀ j, Controlled s (v j)) →
    Converges r u a → Converges s v b →
    Tendsto (fun j => F (i j) (u j) (v j)) atTop (𝓝 (G a b))

variable {F : ℕ → Objective} {G : Objective} {z : ℝ}

theorem limit_extreme (hr : r.L ≤ r.W) (hs : s.L ≤ s.W) (hf : Stable r s F G)
    (w : ℕ → ℝ) (hw : Tendsto w atTop (𝓝 z))
    (hh : ∀ j, ∃ a b, Reduced r a ∧ Reduced s b ∧ F j a b ≤ w j) :
    ∃ a b, Reduced r a ∧ Reduced s b ∧ G a b ≤ z := by
  have hx (j : ℕ) : ∃ x ∈ params r ×ˢ params s, F j (encode x.1) (encode x.2) ≤ w j := by
    obtain ⟨a,b,ha,hb,he⟩ := hh j
    obtain ⟨u,hu,rfl⟩ := reduced_params ha
    obtain ⟨v,hv,rfl⟩ := reduced_params hb
    exact ⟨(u,v),⟨hu,hv⟩,he⟩
  choose x hm he using hx
  obtain ⟨y,hy,i,hi,ht⟩ := ((compact_params r).prod (compact_params s)).tendsto_subseq hm
  have ht₁ : Tendsto (fun j => (x (i j)).1) atTop (𝓝 y.1) := ht.fst_nhds
  have ht₂ : Tendsto (fun j => (x (i j)).2) atTop (𝓝 y.2) := ht.snd_nhds
  have hu := encode_conv hy.1 (fun j => (hm (i j)).1) ht₁
  have hv := encode_conv hy.2 (fun j => (hm (i j)).2) ht₂
  have hg := hf i hi.tendsto_atTop _ _ _ _ (fun j => control_encode hr (hm (i j)).1)
    (fun j => control_encode hs (hm (i j)).2) hu hv
  exact ⟨encode y.1,encode y.2,⟨_,_,_,hy.1,rfl⟩,⟨_,_,_,hy.2,rfl⟩,
    le_of_tendsto_of_tendsto hg (hw.comp hi.tendsto_atTop) (Eventually.of_forall (fun j => he (i j)))⟩

end Subthree.Marginal.Extreme
