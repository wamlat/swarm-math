import Subthree.SpectrumArray

/-! Compactness and convergence for the two families of extremal spectra. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal


abbrev Parameters := ℝ × ℝ × ℝ
def params (r : Range) : Set Parameters := {x | Segment r x.1 x.2.1 x.2.2}
def encode (x : Parameters) := two x.1 x.2.1 x.2.2

lemma closed_params (r : Range) : IsClosed (params r) := by
  have hx : Continuous (fun x : Parameters => x.1) := continuous_fst
  have hy : Continuous (fun x : Parameters => x.2.1) := by fun_prop
  have hz : Continuous (fun x : Parameters => x.2.2) := by fun_prop
  exact (isClosed_le continuous_const hx).inter ((isClosed_le continuous_const hy).inter
    ((isClosed_Icc.preimage hz).inter
      (((isClosed_eq hx continuous_const).inter (isClosed_Icc.preimage hy)).union
        (isClosed_eq (hx.add hy) continuous_const))))

lemma compact_params (r : Range) : IsCompact (params r) := by
  apply (isCompact_Icc (a := (0 : Parameters)) (b := (r.L,max r.L r.W,r.C))).of_isClosed_subset
    (closed_params r)
  rintro x ⟨hx,hy,hz,h⟩
  refine ⟨⟨hx,hy,hz.1⟩,?_,?_,hz.2⟩
  · rcases h with ⟨he,_⟩|he
    · exact he.trans_le r.low
    exact (le_add_of_nonneg_right hy).trans_eq he
  rcases h with ⟨_,he⟩|he
  · exact he.2.trans (le_max_right _ _)
  exact ((le_add_of_nonneg_left hx).trans_eq he).trans (le_max_left _ _)

variable {r : Range} {x : Parameters} {u : ℕ → Parameters}

lemma encode_conv (h : x ∈ params r) (hu : ∀ n, u n ∈ params r) (ht : Tendsto u atTop (𝓝 x)) :
    Converges r (encode ∘ u) (encode x) := by
  intro f hf
  have hc : Tendsto (fun n => (u n).2.2) atTop (𝓝[Icc 0 r.C] x.2.2) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht.snd_nhds.snd_nhds,Eventually.of_forall fun n => (hu n).2.2.1⟩
  exact (ht.fst_nhds.mul_const (f 0)).add (ht.snd_nhds.fst_nhds.mul ((hf _ h.2.2.1).tendsto.comp hc))

lemma reduced_params {a : Action} (ha : Reduced r a) : ∃ x ∈ params r, a = encode x := by
  obtain ⟨b,c,d,h,e⟩ := ha
  exact ⟨(b,c,d),h,e⟩

end Subthree.Marginal.Extreme
