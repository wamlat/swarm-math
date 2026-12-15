import Subthree.MeshLimit

/-! Move through the occupied scales in increasing order. Only
the fractional part of the cumulative shape uses the mesh. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

abbrev Shapes := List (ℝ × ℝ)
def total (l : Shapes) := (l.map Prod.fst).sum
def frac (t : ℝ) := t - (⌊t⌋₊:ℝ)
def remainder (a : ℝ) (l : Shapes) (u : ℝ) :=
  Complex.exp ((frac (total l):ℂ)*logLine u a) * packet l u

lemma frac_range {t : ℝ} (ht : 0 ≤ t) : frac t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le ht),by unfold frac; linarith [Nat.lt_floor_add_one t]⟩

lemma total_nonneg {l : Shapes} (h : ∀ p ∈ l, 0 ≤ p.1) : 0 ≤ total l := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact h p hp

lemma simple_power (b u : ℝ) (n : ℕ) :
    simple b u ^ n = Complex.exp (-((n:ℂ)*logLine u b)) := by
  rw [Complex.exp_neg,Complex.exp_nat_mul,logLine,Complex.exp_log (linear_ne _ _),
    simple,one_div,inv_pow]

lemma remainder_cons (a : ℝ) (p : ℝ × ℝ) (l : Shapes) (hp : 0 ≤ p.1) :
    remainder a (p::l) = fun u =>
      (increment a p.2 (frac (total (p::l))) u * remainder p.2 l u) *
        simple p.2 u ^ (⌊total (p::l)⌋₊ - ⌊total l⌋₊) := by
  funext u
  have hn : ⌊total l⌋₊ ≤ ⌊total (p::l)⌋₊ := by
    apply Nat.floor_mono
    simpa only [total,List.map_cons,List.sum_cons] using le_add_of_nonneg_left (a := total l) hp
  have he : packet (p::l) u = Complex.exp (-(p.1:ℂ)*logLine u p.2) * packet l u := by
    simp only [packet,List.map_cons,List.prod_cons,gamma,logLine]
  rw [remainder,remainder,he,increment,simple_power,Nat.cast_sub hn,
    ← mul_assoc,← mul_assoc,← Complex.exp_add,← Complex.exp_add,
    mul_right_comm _ (packet l u),← Complex.exp_add]
  congr 2
  simp only [frac,total,List.map_cons,List.sum_cons]
  push_cast
  ring

lemma remainder_zero (l : Shapes) : remainder 0 l = packet l := by
  ext u
  simp [remainder,logLine,linear]


end Inverse

end Subthree.Marginal.Extreme
