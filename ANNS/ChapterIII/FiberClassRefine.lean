module

public import ANNS.ChapterIII.FiberCountableStein

/-! # ANNS III.2, equation (218). Refinement on cycles, including variable unions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2370000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.UnionOne

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open Set Function
attribute [local instance] OrderedCech.has_ext
open ANNS.ChapterIII.Bumping
open OrderedCech.Comparison.Along
open OrderedCech.Comparison.Trace
open OrderedCech.Comparison.FrechetCech
open Oka.Grauert Oka.Stein
variable {X : AnalyticSpace} {I J : Type} {U : I → Opens X} {V : J → Opens X}
variable {W Z : Opens X} (M : SheafOfModules.{0} X.R)
open ANNS.ChapterIII.SectionTopology Oka.Grauert.AnalyticSpace Oka.Grauert.Serre Oka.Transfer
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech Topology
open CategoryTheory.Abelian
variable [Cech.Models (X := X) M]

def pullZ (r : Cech.Refines U V) : cycles (X := X) M U →L[ℂ] cycles (X := X) M V :=
  let p := (Cech.restriction (X := X) M r 1).comp (Cech.outgoing (X := X) M U 1).ker.subtypeL
  p.codRestrict (Cech.outgoing (X := X) M V 1).ker (by
    intro z
    change d (sheaf (X := X) M) V 1 (pull (sheaf (X := X) M).obj r 1 z.val) = 0
    have h : d (sheaf (X := X) M) U 1 z.val = 0 := z.property
    rw [d_pull,h,map_zero])

theorem classMap_pull (r : Cech.Refines U V) (e : iSup U = W) (f : iSup V = Z)
    (d : Z ≤ W) (z : cycles (X := X) M U) :
    restrictDerived (X := X) M d 1 (classMap (X := X) M e z) =
      classMap (X := X) M f (pullZ (X := X) M r z) :=
  derived_restrict (X := X) M r e f d z.val z.property

omit [Cech.Models (X := X) M] in
theorem restrict_id (x : atOpen (X := X) M W 1) :
    restrictDerived (X := X) M (le_refl W) 1 x = x := by
  obtain ⟨z,rfl⟩ := (toDerived (X := X) M W 1).surjective x
  rw [restrict_toDerived]
  apply congrArg
  change restrictCoh (sheaf (X := X) M) (le_refl W) 1 z = z
  unfold restrictCoh
  rw [show (homOfLE (le_refl W)).op = 𝟙 _ from rfl,CategoryTheory.Functor.map_id]
  rfl

theorem classMap_refine (r : Cech.Refines U V) (e : iSup U = W) (f : iSup V = W)
    (z : cycles (X := X) M U) :
    classMap (X := X) M f (pullZ (X := X) M r z) = classMap (X := X) M e z :=
  (classMap_pull (X := X) M r e f le_rfl z).symm.trans (restrict_id (X := X) M _)

abbrev delta (V : J → Opens X) := Cech.boundaries (X := X) M V 1

theorem classMap_delta (f : iSup V = W) (c : Cech.Cochains (X := X) M V 0) :
    classMap (X := X) M f (delta (X := X) M V c) = 0 :=
  (derived_zero (X := X) M f _ (delta (X := X) M V c).property).mpr ⟨c,rfl⟩

theorem onto_sum (r : Cech.Refines U V) (e : iSup U = W) (f : iSup V = W)
    (s : Surjective (classMap (X := X) M e)) :
    Surjective ((pullZ (X := X) M r).coprod (delta (X := X) M V)) := by
  intro v
  obtain ⟨u,hu⟩ := s (classMap (X := X) M f v)
  let z := pullZ (X := X) M r u
  have k : classMap (X := X) M f (v - z) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact hu.symm.trans (classMap_refine (X := X) M r e f u).symm
  obtain ⟨y,hy⟩ := (derived_zero (X := X) M f (v-z).val (v-z).property).mp k
  refine ⟨(u,y),?_⟩
  change z + delta (X := X) M V y = v
  rw [show delta (X := X) M V y = v - z from Subtype.ext hy, add_sub_cancel]

end ANNS.ChapterIII.FiberExpansion.UnionOne

