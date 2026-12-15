import Subthree.PrefixFamily

/-! Each input consists of two binary lists sharing one law and one label type at every graph index. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}

structure ListPair (μ : ∀ i, Weights (W i)) (n : ℕ → ℕ) where
  L : ℕ → Type
  [fin : ∀ i, Fintype (L i)]
  [dec : ∀ i, DecidableEq (L i)]
  rows : Bool → Lists W L n
  law : ∀ b, (rows b).μ = μ
  binary : ∀ b, (rows b).Binary

attribute [instance] ListPair.fin ListPair.dec

abbrev Input (μ : ∀ i, Weights (W i)) (n : ℕ → ℕ) := ℕ → ListPair μ n

abbrev Pos (B : Input μ n) (r i : ℕ) := Σ j : Fin (r+1), (B j.val).L i

variable (B : Input μ n)

def lists (r : ℕ) (b : Bool) : Lists W (Pos B r) n where
  μ := μ
  f i := collectRows (fun j : Fin (r+1) => ((B j.val).rows b).f i)
  k := ∑ j : Fin (r+1), ((B j.val).rows b).k
  C := collectCost (fun j : Fin (r+1) => ((B j.val).rows b).C)
  valid := by
    have hh (j : Fin (r+1)) := ((B j.val).rows b).valid
    simp_rw [ListPair.law] at hh
    filter_upwards [eventually_all.mpr hh] with i hi using collect_family (Nat.succ_pos _) hi

lemma binary (r : ℕ) (b : Bool) : (lists B r b).Binary :=
  fun i x t => (B t.1.val).binary b i x t.2

end Subthree.Frob.Prefix
