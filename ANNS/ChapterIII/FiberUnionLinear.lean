module

public import ANNS.ChapterIII.FiberUnionDerived
public import ANNS.ChapterIII.BumpLinearDelta
public import ANNS.ChapterIII.CoherentCechLeray

/-! # ANNS III.2.207. Linear injection from Čech H¹ on an arbitrary cover of an open set. -/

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

abbrev quotient (U : I → Opens X) := Cech.Classes (X := X) M U 1
abbrev toOrdered (U : I → Opens X) := Cech.ordered (X := X) M U 1

theorem trace_scale (z : ℂ) (a : quotient (X := X) M U) :
    result (X := TopCat.of X) U (Set.Subset.refl _) (toOrdered (X := X) M U (z • a)) =
      Sheaf.H.map (Trace.map (iSup U : Opens X) (mult M (X.scalars z))) 1
        (result (X := TopCat.of X) U (Set.Subset.refl _) (toOrdered (X := X) M U a)) := by
  unfold result toOrdered
  rw [Cech.smul_ordered,onCoh_natural,kappa_natural]

theorem into_scale (e : iSup U = W) (z : ℂ) (a : quotient (X := X) M U) :
    let _ := atOpenScalars (X := X) M W 1
    into (X := X) M e (toOrdered (X := X) M U (z • a)) =
      z • into (X := X) M e (toOrdered (X := X) M U a) := by
  subst W
  let _ := atOpenScalars (X := X) M (iSup U) 1
  let F := sheaf (X := X) M
  change toDerived (X := X) M (iSup U) 1 (atDomain F rfl _) =
    z • toDerived (X := X) M (iSup U) 1 (atDomain F rfl _)
  rw [← derived_mult,at_union,at_union]
  apply congrArg
  apply (theta_iso (iSup U) F 1).1
  rw [theta_map,union_theta,union_theta]
  exact trace_scale (X := X) M z a

def linear (e : iSup U = W) :
    let _ := atOpenScalars (X := X) M W 1
    quotient (X := X) M U →ₗ[ℂ] atOpen (X := X) M W 1 :=
  let _ := atOpenScalars (X := X) M W 1
  { (into (X := X) M e).comp (toOrdered (X := X) M U).toAddMonoidHom with
    map_smul' := into_scale (X := X) M e }

theorem linear_injective (e : iSup U = W) :
    Injective (linear (X := X) M e) :=
  (into_inj (X := X) M e).comp (toOrdered (X := X) M U).injective

theorem linear_surjective (e : iSup U = W) (l : OnUnion (sheaf (X := X) M) U) :
    Surjective (linear (X := X) M e) :=
  (into_surj (X := X) M e l).comp (toOrdered (X := X) M U).surjective

end ANNS.ChapterIII.FiberExpansion.UnionOne

