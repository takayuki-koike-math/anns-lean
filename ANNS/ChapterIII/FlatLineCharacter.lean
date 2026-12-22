module

public import ANNS.ChapterIII.FlatLineCriterionSections

/-! # ANNS III.2.197. Global sections in terms of the unique sheaf cohomology class of III.2.130 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology
open Descent Descent.Frame Potentials Plurisubharmonic Plurisubharmonic.Space Plurisubharmonic.Poles
variable {X : LocRingSpC} {U V W : Opens X.space} {M : Modules.Mod X.space.toRingedSpace}
variable (b : Framing M)

open SpaceBundle RankDescent
attribute [local instance] action

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext
open Potentials.FlatLines

variable [CompactSpace X.space] [ConnectedSpace X.space]

theorem by_character (h : IsComplexSpace X) (r : Reduced X) (n : Modules.Invertible M)
    (c : Hs (loc X) 1) (hc : sheafI X c = lineClass M n) :
    Module.Finite ℂ (group M) ∧
      Module.finrank ℂ (group M) = if c = 0 then 1 else 0 := by
  have hf := (sheaf_image_iff n).mp ⟨c,hc⟩
  obtain ⟨f,j,k⟩ := via_class h r n hf
  refine ⟨f,?_⟩
  split
  · rename_i t
    rw [k,← hc,t,map_zero]
  · rename_i t
    exact j.resolve_right (fun e => t (sheaf_injective h (hc.trans ((k.mp e).trans (map_zero _).symm))))

theorem character_formula (h : IsComplexSpace X) (r : Reduced X) (n : Modules.Invertible M)
    (d : SpaceBundle.Flat.definition_2_123 X M 1) :
    ∃! c : Hs (loc X) 1, sheafI X c = lineClass M n ∧
      Module.finrank ℂ (group M) = if c = 0 then 1 else 0 := by
  obtain ⟨c,hc,j⟩ := (sheaf_unique h n).mp d
  exact ⟨c,⟨hc,(by_character h r n c hc).2⟩,fun y hy => j y hy.1⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine
