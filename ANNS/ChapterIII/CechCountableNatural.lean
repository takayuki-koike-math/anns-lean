module

public import ANNS.ChapterIII.CechRefinementEquiv

/-! # ANNS III.2.161, (218). Transport to sheaf cohomology and independence of refinement -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology.Cech

open Oka.Grauert Oka.Transfer
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open Set
open scoped ANNS.ChapterIII.SectionTopology
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R}
variable {ι κ : Type} {U : ι → Opens X} {V : κ → Opens X}
variable [Models M]
open ANNS.CompactCohomology ANNS.TopologicalCohomology
open OrderedCech.Comparison Oka.Grauert.Serre
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre
open ANNS.ChapterII.Underlying

variable (M)


open Topology
variable (u : Leray (ab M) U) (q : ℕ)

/-- (218) transported by II.3.79 and II.3.61, with no separation quotient. -/
@[instance_reducible] def naturalTopology (u : Leray (ab M) U) (q : ℕ) : TopologicalSpace (derivedGroup M q) :=
  TopologicalSpace.induced (derived M u q).symm inferInstance

def lerayHomeo (u : Leray (ab M) U) (q : ℕ) :
    let _ := scalarModule M X.scalars q
    let _ := naturalTopology M u q
    Classes M U q ≃L[ℂ] derivedGroup M q := by
  let _ := scalarModule M X.scalars q
  let _ := naturalTopology M u q
  exact ⟨derived M u q,continuous_induced_rng.mpr
    (continuous_id.congr fun x => ((derived M u q).symm_apply_apply x).symm),
      continuous_induced_dom⟩

theorem formula_218 :
    let _ := naturalTopology M u q
    IsQuotientMap (toDerived M u q) := by
  let _ := scalarModule M X.scalars q
  let _ := naturalTopology M u q
  exact (lerayHomeo M u q).toHomeomorph.isQuotientMap.comp
    (boundaries M U q).range.isQuotientMap_mkQ

variable [Countable ι] [Countable κ] (v : Leray (ab M) V)

theorem refinement (r : Refines U V) :
    naturalTopology M u q = naturalTopology M v q := by
  let _ := scalarModule M X.scalars q
  have e : (derived M v q).symm =
      ((derived M u q).symm.trans (refineEquiv M r u v q).toLinearEquiv) := by
    ext x
    apply (derived M v q).injective
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.trans_apply]
    exact ((derived_refine M r u v q _).trans ((derived M u q).apply_symm_apply x)).symm
  unfold naturalTopology
  rw [e]
  change _ = TopologicalSpace.induced ((refineEquiv M r u v q) ∘ (derived M u q).symm) _
  rw [← induced_compose]
  exact congrArg (TopologicalSpace.induced (derived M u q).symm)
    (refineEquiv M r u v q).toHomeomorph.isInducing.eq_induced

theorem common_leray {τ : Type} [Countable τ] {W : τ → Opens X}
    (w : Leray (ab M) W) (r : Refines U W) (s : Refines V W) :
    naturalTopology M u q = naturalTopology M v q :=
  (refinement M u q w r).trans (refinement M v q w s).symm


end ANNS.ChapterIII.SectionTopology.Cech
