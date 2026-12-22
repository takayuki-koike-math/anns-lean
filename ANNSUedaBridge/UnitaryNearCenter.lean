module

public import ANNSUedaBridge.OpenUnitaryNatural

/-! # ANNS IV.6.4–5. A compact embedded center and its unique unitary flat class. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.AlgebraicTopology ANNS.LineClass ANNS.CousinData ANNS.CousinData.Flat
open Potentials FlatLines OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterII.Transition FlatClass FlatClass.Extension
open scoped Classical
namespace ComparisonLine
attribute [local instance] has_ext
variable {R T : LocRingSpC} {X : TopCat.{0}} {Z : Set X}
set_option maxHeartbeats 440000
set_option maxRecDepth 5500
variable {Y : TopCat.{0}}
open LocRingSpC
attribute [local instance] OpenLift.incl_open
variable {S : LocRingSpC} {U V W : Opens R.space}

variable (f : T ⟶ R)
open SpaceBundle
variable {f}

/-- A unitary extension on a representative neighborhood whose restriction
is the prescribed holomorphic Picard class on the center. -/
structure Lift (f : T ⟶ R) (l : Pic T) where
  V : Opens R.space
  contains : base f ⊆ (V : Set R.space)
  flat : Ph V
  same : pull (core f contains) (FlatLines.I (R.restrict V) flat) = l

variable [CompactSpace T.space]

def pointmap (f : T ⟶ R) : T.space → R.space := f.val.base

omit [CompactSpace T.space] in
theorem pointmap_continuous (f : T ⟶ R) : Continuous (pointmap f) :=
  f.val.base.hom.continuous

theorem base_compact (f : T ⟶ R) : IsCompact (base f) :=
  by
    have k := isCompact_range (pointmap_continuous f)
    exact k

variable [T3Space R.space]
def identify (i : Injective f.val.base) : T.space ≃ₜ base f :=
  ((pointmap_continuous f).isClosedEmbedding (show Injective (pointmap f) from i)).toIsEmbedding.toHomeomorph

theorem identify_apply (i : Injective f.val.base) (x : T.space) :
    (identify i x).val = f.val.base x := rfl

theorem lift_exists (i : Injective f.val.base) {l : Pic T}
    (t : l ∈ range (FlatLines.I T)) : Nonempty (Lift f l) := by
  obtain ⟨a,rfl⟩ := t
  let e := fromCenter f (identify i)
  obtain ⟨V,h,b,j⟩ := extension (X:=R.space.toTopCat) (base_compact f) (e.symm a)
  refine ⟨V,h,b,?_⟩
  refine (core_phase f (identify i) (identify_apply i) h b).trans ?_
  exact congrArg (FlatLines.I T) ((congrArg e j).trans (e.apply_symm_apply _))

theorem lift_invertible (i : Injective f.val.base)
    {M : Modules.Mod T.space.toRingedSpace} (m : Modules.Invertible M)
    (t : SpaceBundle.Flat.definition_2_123 T M 1) :
    Nonempty (Lift f (Descent.lineClass M m)) :=
  lift_exists i ((FlatLines.image_iff_flat m).mpr t)

end ComparisonLine
end
end ANNS.ChapterIV.JetTopology
