module

public import ANNS.ChapterIII.ParallelBlowup

/-! # ANNS III.2.71–72. Control of all tails, including the levels before local stabilization -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R T S L G : LocRingSpC} {ι : Type} {n k : ℕ}
variable {π : T ⟶ R} {Z : Set R.space}

variable (u : Tower π Z) (ha : AnalyticSubset R Z) (hd : Dense Zᶜ)

theorem centre (n : ℕ) :
    ∃ B ⊆ (u.initial n).val.base ⁻¹' Z, Stage (u.edge n) B := by
  rcases u.stage n with e | ⟨B,b,hb⟩
  · exact ⟨∅,empty_subset _,empty_stage e⟩
  exact ⟨B,hb,b⟩

include ha hd

theorem level_dense (n : ℕ) : Dense ((u.initial n).val.base ⁻¹' Z)ᶜ :=
  (u.initial_over ha hd n).dense

theorem edge_over (n : ℕ) : Over (u.edge n) ((u.initial n).val.base ⁻¹' Z) := by
  obtain ⟨_,hb,b⟩ := centre u n
  exact b.over.enlarge (analytic_preimage ha _) (level_dense u ha hd n) hb

theorem backward (n : ℕ) (a : Over (u.tail (n+1)) ((u.initial (n+1)).val.base ⁻¹' Z)) :
    Over (u.tail n) ((u.initial n).val.base ⁻¹' Z) := by
  rw [u.compatible n]
  apply a.comp (edge_over u ha hd n) (analytic_preimage ha _) (level_dense u ha hd n)
    Subset.rfl
  rw [u.next]
  exact Subset.rfl

theorem tail_over (n : ℕ) : Over (u.tail n) ((u.initial n).val.base ⁻¹' Z) := by
  obtain ⟨m,⟨B,hb,ht,_⟩,hm⟩ :=
    ((u.finite ∅ isCompact_empty).and (eventually_ge_atTop n)).exists
  have a : Over (u.tail m) ((u.initial m).val.base ⁻¹' Z) :=
    ht.enlarge (analytic_preimage ha _) (level_dense u ha hd m)
      (hb.trans (preimage_mono sdiff_subset))
  exact Nat.decreasingInduction (motive := fun i _ =>
    Over (u.tail i) ((u.initial i).val.base ⁻¹' Z)) (fun i _ => backward u ha hd i) a hm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel
