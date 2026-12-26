module

public import ANNSUedaBridge.JetComparisonCone

/-! # ANNS IV.2.28. The categorical complex comparison and derived module cohomology -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
open FormalModules ANNS.ChapterIV
namespace JetCohomology

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {ι : Type} {R : LocRingSpC} {M N : Sh R}
open FormalSpace
variable {J : DefiningIdeal R} {P : Sh R} {m n : ℕ}
attribute [local instance] centerModule jetModule formalModule



variable (A : ANM) [CompactSpace A.center.space] {F G : Sh A.X}
    (hF : Coherent F) (q : ℕ)

/-- The genuine limit in the category of complex vector spaces. -/
def module_283 : ModuleCat.of ℂ (onFormal A.I F q) ≅ limit (linearJets A.I F q) :=
  (linear_283 A hF q).toModuleIso ≪≫
    (compatibleIsLimit A.I F q).conePointUniqueUpToIso (limit.isLimit _)

theorem module_283_proj (n : ℕ) :
    (module_283 A hF q).hom ≫ limit.π (linearJets A.I F q) (op n) =
      ModuleCat.ofHom (formalCoefficient A hF q n) := by
  let e := (linear_283 A hF q).toModuleIso
  let a := compatibleIsLimit A.I F q
  let b := limit.isLimit (linearJets A.I F q)
  have t := IsLimit.conePointUniqueUpToIso_hom_comp a b (op n)
  exact (Category.assoc e.hom (a.conePointUniqueUpToIso b).hom
    (limit.π (linearJets A.I F q) (op n))).trans
    (congrArg (fun g : (compatibleCone A.I F q).pt ⟶ (linearJets A.I F q).obj (op n) =>
      e.hom ≫ g) t)

/-- Starting instead with derived module cohomology as in II.3.61. -/
def derived_283 :
    let _ := CartanSerre.scalarModule (sheaf A.I F) (object A.I).scalar q
    CartanSerre.cohomology (object A.I) (sheaf A.I F) q ≃ₗ[ℂ] compatible A.I F q :=
  let _ := CartanSerre.scalarModule (sheaf A.I F) (object A.I).scalar q
  (CartanSerre.linearComparison (sheaf A.I F) (object A.I).scalar q).trans
    (linear_283 A hF q)

theorem derived_283_apply (x : CartanSerre.cohomology (object A.I) (sheaf A.I F) q)
    (n : ℕ) :
    (derived_283 A hF q x).val n = coefficient A hF q n
      (CartanSerre.linearComparison (sheaf A.I F) (object A.I).scalar q x) :=
  linear_283_apply A hF q _ n

end JetCohomology
end ANNS.ChapterIV.SteinLimit
