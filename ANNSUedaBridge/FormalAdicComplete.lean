module

public import ANNSUedaBridge.FormalAdicAgain

/-! # ANNS IV.2.18. The canonical map to the intrinsic completion is an isomorphism -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open Tower
namespace FormalSpace
open JetStage

open TopCat.Presheaf

theorem entry_bijective_of_sections (J : DefiningIdeal R)
    (v : ∀ U : Opens R.space, Bijective (Model.restrictAnalytic J J.support U)) (p : J.base) :
    Bijective (Model.entry J p) := by
  have : ∀ U, IsIso ((ambientHom J).app U) :=
    fun U => (ConcreteCategory.isIso_iff_bijective _).mpr (v U.unop)
  let _ := NatIso.isIso_of_isIso_app (ambientHom J)
  let f := (stalkFunctor CommRingCat (X:=R.space.toTopCat) p.val).map (ambientHom J)
  let g := (Model.presheaf J J.support).stalkPushforward CommRingCat J.j p
  have e : Bijective g := (ConcreteCategory.isIso_iff_bijective _).mp
    (stalkPushforward.stalkPushforward_iso_of_isInducing _
      Topology.IsInducing.subtypeVal _ _)
  have k : Bijective f := (ConcreteCategory.isIso_iff_bijective _).mp (by
    unfold f
    infer_instance)
  rw [← ambient_stalk J p]
  exact e.comp k

theorem complete_intrinsic (h : IsComplexSpace R) (hj : J.IsCoherent) :
    IsIso (inclusionMap (Intrinsic.ideal (object J))) := by
  apply (isIso_criterion _ (Intrinsic.support _)).mpr
  exact entry_bijective_of_sections _ (Recompletion.bijective h hj)

theorem complete_intrinsic_sheaf (h : IsComplexSpace R) (hj : J.IsCoherent) :
    IsIso (naturalComparison (Intrinsic.ideal (object J))) :=
  (comparison_iso_iff _ (Intrinsic.support _)).mpr (complete_intrinsic h hj)

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
