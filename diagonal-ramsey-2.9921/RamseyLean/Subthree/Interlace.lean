import Subthree.MixtureLimit

/-! The product of two interlacing ratios is governed by an
elementary convex combination. The shared endpoint may coincide
with either or both poles. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

variable {a b c v w : ℝ} {A B : ℝ → ℂ}

lemma interp (hne : v < w) :
    (fun u => simple v u * linear b u * simple w u) =
      combine ((b-v)/(w-v)) (simple v) (simple w) := by
  funext u
  have ht : ((w:ℂ) - v) ≠ 0 := by exact_mod_cast (sub_pos.mpr hne).ne'
  have he (r) : linear r u = 1+(r:ℂ)*freq u := by
    unfold linear freq
    push_cast
    ring
  have hp := linear_ne v u
  have hq := linear_ne w u
  simp only [simple,combine,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one]
  field_simp [hp,hq,ht]
  simp only [he]
  ring

lemma Mix.cross (hv : v ∈ Icc a b) (hw : w ∈ Icc b c) :
    Mix a c (fun u => simple v u * linear b u * simple w u) := by
  rcases (hv.2.trans hw.1).eq_or_lt with h|h
  · have h' := le_antisymm hv.2 (hw.1.trans_eq h.symm)
    subst w
    subst b
    have he : (fun u => simple v u * linear v u * simple v u) = simple v := by
      funext u
      rw [simple,div_mul_cancel₀ _ (linear_ne _ _),one_mul]
    rw [he]
    exact single ⟨hv.1,hw.2⟩
  rw [interp (b := b) h]
  have ht : (b-v)/(w-v) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr h.le),
      (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right hw.1 v)⟩
  exact join ht (single ⟨hv.1,h.le.trans hw.2⟩) (single ⟨hv.1.trans h.le,hw.2⟩)

lemma Mix.crossRight (hv : v ∈ Icc a b) (h : Mix b c B) :
    Mix a c (fun u => simple v u * linear b u * B u) := by
  induction h with
  | single hw => exact cross hv hw
  | @join U V t ht _ _ ih ik =>
    have he : (fun u => simple v u * linear b u * combine t U V u) =
        combine t (fun u => simple v u * linear b u * U u)
          (fun u => simple v u * linear b u * V u) := by funext u; unfold combine; ring
    rw [he]
    exact join ht ih ik

theorem Mix.chain (h : Mix a b A) (k : Mix b c B) :
    Mix a c (fun u => A u * linear b u * B u) := by
  induction h with
  | single hv => exact crossRight hv k
  | @join U V t ht _ _ ih ik =>
    have he : (fun u => combine t U V u * linear b u * B u) =
        combine t (fun u => U u * linear b u * B u)
          (fun u => V u * linear b u * B u) := by funext u; unfold combine; ring
    rw [he]
    exact join ht ih ik

lemma Mix.reflect (h : Mix a b A) : Mix (-b) (-a) (fun u => A (-u)) := by
  induction h with
  | @single σ hs =>
    have he : (fun u => simple σ (-u)) = simple (-σ) := by funext u; simp [simple,linear]
    rw [he]
    exact single ⟨neg_le_neg hs.2,neg_le_neg hs.1⟩
  | join ht _ _ ih ik => exact join ht ih ik


end Inverse

end Subthree.Marginal.Extreme
