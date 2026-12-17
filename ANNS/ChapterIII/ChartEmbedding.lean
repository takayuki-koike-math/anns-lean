module

public import ANNS.ChapterIII.AtlasOpenMaps
public import ANNS.ChapterIII.LocalComplexModel

/-! # ANNS III.2.1. A chart identifies its domain with the open coordinate model -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

namespace ChartModel

variable {a : Chart X}

def source (a : Chart X) : Opens X := ⟨a.e.source,a.e.open_source⟩
def target (a : Chart X) : Opens (H a.dim) := ⟨a.e.target,a.e.open_target⟩

def param (a : Chart X) (v : target a) : X := a.e.symm v.val

theorem param_regular (h : A.Admits a) : (domain (target a)).Regular A (param a) := by
  intro v
  have hs : param a v ∈ a.e.source := a.e.map_target v.property
  apply (regularAt_iff h hs).mpr
  refine ⟨(a.e.continuousAt_symm v.property).comp continuousAt_subtypeVal,?_⟩
  apply good_pi.mp
  refine (domain_val _ _).congr (Eventually.of_forall fun y ↦ ?_)
  exact (a.e.right_inv y.property).symm

theorem param_reflects (h : A.Admits a) :
    (domain (target a)).Reflects A (param a) := by
  intro v g hg
  have hp : param a v ∈ a.e.source := a.e.map_target v.property
  have hr : AnalyticAt ℂ (g ∘ a.e.symm) v.val :=
    (domain_iff (u := g ∘ a.e.symm) (fun _ ↦ rfl)).mp hg
  apply (good_iff h hp).mpr
  unfold InChart param
  rw [a.e.right_inv v.property]
  exact hr

theorem param_open (h : A.Admits a) :
    LocallyRingedSpace.IsOpenImmersion (morphism (param_regular h)).val :=
  immersion _ a.e.symm.isOpenEmbedding_restrict (param_reflects h)

theorem chart_iso (h : A.Admits a) :
    Nonempty (A.object.restrict (source a) ≅ (domain (target a)).object) := by
  let i := LocRingSpC.inclusion A.object (source a)
  have : LocallyRingedSpace.IsOpenImmersion i.val :=
    LocallyRingedSpace.IsOpenImmersion.ofRestrict _ _
  have := param_open h
  refine ⟨LocRingSpC.sameRange i (morphism (param_regular h)) ?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨⟨a.e x.val,a.e.map_source x.property⟩,a.e.left_inv x.property⟩
  · rintro ⟨v,rfl⟩
    exact ⟨⟨param a v,a.e.map_target v.property⟩,rfl⟩

end ChartModel

end Atlas

end ANNS.ChapterIII.ComplexGeometry
