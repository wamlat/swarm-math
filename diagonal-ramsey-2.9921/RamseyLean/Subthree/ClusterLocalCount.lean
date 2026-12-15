import Subthree.ClusterLocalExact

/-! The stage count is an ordinary match kernel. It counts the original selections exactly on successful stages. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells MeasureTheory
variable {S : Lists W L n}
variable [∀ i, DecidableEq (L i)]
  {P : ∀ i, L i → Finset (L i) → Prop} {r i : ℕ} {w : Loeb.Pair W i}

def localList (R S : Lists W L n) (r : ℕ) (P : ∀ i, L i → Finset (L i) → Prop) :=
  (R.leftStage S r).onlyClass (R.stageClass S r P)

def stageCount (R S : Lists W L n) (r : ℕ) (P : ∀ i, L i → Finset (L i) → Prop) :=
  paired ((R.localList S r P).matchKernel (R.rightStage S r))

lemma stage_count (hu : R.Binary) (hv : S.Binary) (r : ℕ)
    (P : ∀ i, L i → Finset (L i) → Prop) (i : ℕ) (w : Loeb.Pair W i) :
    R.stageCount S r P i w = ((R.stageSet S r P i w).card:ℝ) :=
  Bits.class_count (u := (R.leftStage S r).f i) (v := (R.rightStage S r).f i)
    (hu.stage _ _ _ i) (hv.stage _ _ _ i) (R.stageClass S r P i) w

lemma stage_exact (hu : R.Binary) (hv : S.Binary) (hr : pairLevel (n i) ≤ Labels.radius r)
    (he : Clustered (R.larger S i) (n i) r (R.found S i w)) (P : ∀ i, L i → Finset (L i) → Prop) :
    R.stageCount S r P i w = ((R.localSet S P i w).card:ℝ) := by
  rw [stage_count hu hv]
  apply congrArg Nat.cast
  apply card_bij (fun t _ => t.1)
  · exact fun t ht => ((exact_member hu hr he t).mp ht).1
  · exact fun _ ha _ hb => R.stage_inj S r P i w ha hb
  intro l hl
  exact ⟨(l,R.labelAt S r i w l),(exact_member hu hr he _).mpr ⟨hl,rfl⟩,rfl⟩

end Subthree.Frob.Lists
