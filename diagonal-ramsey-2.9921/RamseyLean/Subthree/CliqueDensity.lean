import Subthree.CliqueParameters

/-! A uniform lower bound for either color's degree on at least half of any exponentially diffuse law. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace ES
variable {V : Type} [Fintype V] [DecidableEq V]
  {C : Colour V} {W Q S Y Z : Finset V} {μ : Weights V}
  {N k : ℕ} {j : Bool} {p a b c d t δ ε : ℝ}

def small (C : Colour V) (j : Bool) (μ : Weights V) (d : ℝ) :=
  univ.filter fun x => degree C j μ x ≤ d

lemma swap_degree (C : Colour V) (μ : Weights V) (v : V) :
    degree C.swap true μ v = degree C false μ v := by
  simp [degree,Colour.Adj,Colour.swap]

lemma sparse_vertices (hb : C.Bad univ N N) (hp : 0 < p) (hu : p < 1) (hd : 0 < d)
    (ha : ∀ x, μ.mass x ≤ exp (-c*N)) (ht : exp (-c*N) ≤ d)
    (hs : exp ((rate p d - c)*N - log p) ≤ 1/4) (j : Bool) :
    mass μ (small C j μ d) ≤ 1/2 := by
  have hr (D : Colour V) (h : D.Bad univ N N) : mass μ (small D true μ d) ≤ 1/2 :=
    low_red ⟨h.1.sub (subset_univ _),h.2.sub (subset_univ _)⟩ hp hu hd ha ht hs
      fun _ hx => (mem_filter.mp hx).2
  cases j
  · simpa only [small,swap_degree] using hr C.swap hb.swap
  exact hr C hb

structure DensityBound (c d : ℝ) : Prop where
  pos : 0 < d
  half : d ≤ 1/2
  holds : ∀ᶠ N : ℕ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] (C : Colour V)
    (μ : Weights V), C.Bad univ N N → (∀ x, μ.mass x ≤ exp (-c*N)) →
    ∀ j, mass μ (small C j μ d) ≤ 1/2

theorem density_bound (hc : 0 < c) : ∃ d, DensityBound c d := by
  obtain ⟨p,d,hp,hu,hd,hq,hr⟩ := small_rate hc
  refine ⟨d,hd,hq,?_⟩
  filter_upwards [atom_small hc hd,(decays (sub_neg.mpr hr) (log p)).eventually
    (ge_mem_nhds (by norm_num : (0:ℝ)<1/4))] with N ht hs
  exact fun _ _ hb ha => sparse_vertices hb hp hu hd ha ht hs

end ES

end Subthree
