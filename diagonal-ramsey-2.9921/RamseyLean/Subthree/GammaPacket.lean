import Subthree.RestorePole
import Subthree.MinimumShape

/-! Factor the finite-array transforms into a real exponential, a phase,
a Gaussian and independent gamma factors of either orientation. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

def linear (σ u : ℝ) := 1 + ((σ*u:ℝ):ℂ)*Complex.I
def gamma (α σ u : ℝ) := Complex.exp (-(α:ℂ)*Complex.log (linear σ u))

lemma linear_re (σ u : ℝ) : (linear σ u).re = 1 := by simp [linear]

lemma linear_ne (σ u : ℝ) : linear σ u ≠ 0 := by
  intro h
  simpa [h] using linear_re σ u

def packet (l : List (ℝ × ℝ)) (u : ℝ) := (l.map fun p => gamma p.1 p.2 u).prod
def Legal (l : List (ℝ × ℝ)) := ∀ p ∈ l, 0 ≤ p.1 ∧ |p.2| ≤ 2

def carrier (a D z u : ℝ) :=
  Complex.exp (((a-D*u^2:ℝ):ℂ) + ((u*z:ℝ):ℂ)*Complex.I)

def Pack (A : ℝ → ℂ) : Prop :=
  ∃ a D z l, 0 ≤ D ∧ Legal l ∧ ∀ u, A u = carrier a D z u * packet l u

lemma packet_append (l r : List (ℝ × ℝ)) (u : ℝ) :
    packet (l++r) u = packet l u * packet r u := by simp [packet]

lemma carrier_add (a b D E z w u : ℝ) :
    carrier (a+b) (D+E) (z+w) u = carrier a D z u * carrier b E w u := by
  unfold carrier
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

variable {A B : ℝ → ℂ}

lemma Pack.mul (h : Pack A) (k : Pack B) : Pack (fun u => A u * B u) := by
  obtain ⟨a,D,z,l,hd,hl,ha⟩ := h
  obtain ⟨b,E,w,r,he,hr,hb⟩ := k
  refine ⟨a+b,D+E,z+w,l++r,add_nonneg hd he,?_,?_⟩
  · intro p hp
    exact (List.mem_append.mp hp).elim (hl p) (hr p)
  intro u
  dsimp only
  rw [ha,hb,packet_append,carrier_add]
  ring

lemma Pack.reflect (h : Pack A) : Pack (fun u => A (-u)) := by
  obtain ⟨a,D,z,l,hd,hl,ha⟩ := h
  refine ⟨a,D,-z,l.map (fun p => (p.1,-p.2)),hd,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    simpa only [abs_neg] using hl q hq
  intro u
  dsimp only
  rw [ha]
  simp [packet,List.map_map,Function.comp_def,gamma,linear,carrier]

lemma Pack.prod {ι : Type} {f : ι → ℝ → ℂ} (s : Finset ι)
    (h : ∀ i, Pack (f i)) : Pack (fun u => ∏ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,0,[],le_rfl,by simp [Legal],by simp [carrier,packet]⟩
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i).mul ih


end Inverse

end Subthree.Marginal.Extreme
