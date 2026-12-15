import Subthree.VarianceSlot

/-! Variations within an array of fixed length. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

variable {r : Range} {n : ℕ} {p : ArrayV n} {c v t : ℝ}

def transfer (p : ArrayV n) (i : Fin n) (v t : ℝ) : ArrayV n :=
  (fun j => (1-t)*p.1 j + if j = i then t*v else 0,p.2)

lemma transfer_act (i : Fin n) :
    act (transfer p i v t) = path (act p) (single v (p.2 i)) t := by
  ext f
  simp [act,path,single,transfer,add_mul,sum_add_distrib,ite_mul,mul_assoc,mul_sum]

lemma transfer_mass (i : Fin n) : mass (transfer p i v t) = (1-t)*mass p + t*v := by
  simp [mass,transfer,sum_add_distrib,mul_sum]

lemma transfer_ok (h : p ∈ allowed r n) (hv : v ∈ Icc r.L r.W) (ht : t ∈ Icc (0:ℝ) 1)
    (i : Fin n) : transfer p i v t ∈ allowed r n := by
  have hn := sub_nonneg.mpr ht.2
  refine ⟨fun j => add_nonneg (mul_nonneg hn (h.1 j))
    (ite_nonneg (mul_nonneg ht.1 (r.low.trans hv.1)) le_rfl),h.2.1,?_⟩
  rw [transfer_mass]
  exact (convex_Icc _ _ h.2.2 hv hn ht.1 (by ring))

lemma path_ok (h : Slot r p c) (hv : v ∈ Icc r.L r.W) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ q ∈ allowed r n, act q = path (act p) (single v c) t := by
  obtain ⟨q,hq,he,i,rfl⟩ := h
  exact ⟨_,transfer_ok hq hv ht i,by rw [transfer_act,he]⟩

def Variation (F : Action → ℝ) (r : Range) (p : ArrayV n) (T : ℝ → ℝ) : Prop :=
  ∀ c ∈ Icc (0:ℝ) r.C, ∀ v ∈ Icc r.L r.W,
    HasDerivWithinAt (fun t => F (path (act p) (single v c) t))
      (v*T c - act p T) (Ioi 0) 0

lemma slope_right {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivWithinAt f d (Ioi 0) 0)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, f 0 ≤ f t) : 0 ≤ d := by
  have hs : Set.Ioi (0:ℝ) \ {0} = Set.Ioi (0:ℝ) := by
    ext x
    exact ⟨fun h => h.1,fun hx => ⟨hx,(show (0:ℝ) < x from hx).ne'⟩⟩
  rw [hasDerivWithinAt_iff_tendsto_slope,hs] at hd
  apply ge_of_tendsto hd
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds zero_lt_one)] with t ht hu
  rw [slope_def_field,sub_zero]
  exact div_nonneg (sub_nonneg.mpr (hm t ⟨(le_of_lt ht),(le_of_lt hu)⟩)) (le_of_lt ht)

def Stationary (r : Range) (p : ArrayV n) (T : ℝ → ℝ) : Prop :=
  ∀ c ∈ Icc (0:ℝ) r.C, Slot r p c → ∀ v ∈ Icc r.L r.W, act p T ≤ v*T c

theorem variation_stationary {F : Action → ℝ} {T : ℝ → ℝ} (hd : Variation F r p T)
    (hm : IsMinOn (fun q => F (act q)) (allowed r n) p) : Stationary r p T := by
  intro c hc hk v hv
  apply sub_nonneg.mp (slope_right (hd c hc v hv) _)
  intro t ht
  obtain ⟨q,hq,he⟩ := path_ok hk hv ht
  rw [path_zero,← he]
  exact hm hq

end Subthree.Marginal.Extreme
