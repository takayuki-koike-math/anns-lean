module

public import ANNS.ChapterIII.FiberNaturalTopology
public import ANNS.ChapterIII.KazamaCompactTVS

/-! # ANNS III.2, equation (218). Comparison isomorphisms of topological vector spaces. -/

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

open Topology

theorem linear_continuous [Countable I] (e : iSup U = W) :
    let _ := topology (X := X) M W
    Continuous (linear (X := X) M e) :=
  let _ := topology (X := X) M W
  (Cech.boundaries (X := X) M U 1).range.isQuotientMap_mkQ.continuous_iff.mpr
    (classMap_continuous (X := X) M e)

def present [Countable I] (e : iSup U = W) (s : Surjective (linear (X := X) M e)) :
    let _ := atOpenScalars (X := X) M W 1
    let _ := topology (X := X) M W
    quotient (X := X) M U ≃L[ℂ] atOpen (X := X) M W 1 := by
  let _ := atOpenScalars (X := X) M W 1
  let _ := topology (X := X) M W
  let t := LinearEquiv.ofBijective (linear (X := X) M e) ⟨linear_injective (X := X) M e,s⟩
  refine {t with continuous_toFun := linear_continuous (X := X) M e, continuous_invFun := ?_}
  have b : Surjective (classMap (X := X) M e) :=
    s.comp (Cech.boundaries (X := X) M U 1).range.mkQ_surjective
  apply (quotient_map (X := X) M e b).continuous_iff.mpr
  exact (projection_continuous (X := X) M U).congr fun _ => (t.symm_apply_apply _).symm

def leray_iso [Countable I] (e : iSup U = W) (l : OnUnion (sheaf (X := X) M) U) :
    let _ := atOpenScalars (X := X) M W 1
    let _ := topology (X := X) M W
    quotient (X := X) M U ≃L[ℂ] atOpen (X := X) M W 1 :=
  present (X := X) M e (linear_surjective (X := X) M e l)

theorem leray_iso_apply [Countable I] (e : iSup U = W) (l : OnUnion (sheaf (X := X) M) U)
    (z : cycles (X := X) M U) :
    leray_iso (X := X) M e l (projection (X := X) M U z) =
      classMap (X := X) M e z := rfl

theorem natural_tvs (W : Opens X) :
    let _ := atOpenScalars (X := X) M W 1
    let _ := topology (X := X) M W
    IsTopologicalAddGroup (atOpen (X := X) M W 1) ∧ ContinuousSMul ℂ (atOpen (X := X) M W 1) := by
  let _ := atOpenScalars (X := X) M W 1
  let _ := topology (X := X) M W
  let P := chosen (X := X) W
  let e := (leray_iso (X := X) M P.covers (P.leray (X := X) M)).symm
  exact Kazama.Suspension.induced_tvs e.toLinearEquiv.toLinearMap e.toHomeomorph.isEmbedding

end ANNS.ChapterIII.FiberExpansion.UnionOne
