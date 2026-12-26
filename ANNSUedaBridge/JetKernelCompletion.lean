module

public import ANNSUedaBridge.JetKernelScalar

/-! # ANNS IV.2.29. Complex constants on the completed ring and linearity of the completion map -/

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


open Oka.Grauert.Serre

theorem direct_scalar (J : DefiningIdeal R) (G : Sh (object J)) (z : ℂ) :
    mult ((Completed.push J).obj G) (R.scalar z) =
      (pushed J.j).map (mult G ((object J).scalar z)) := by
  ext U x
  change Model.restrictAnalytic J J.support U.unop
      (R.space.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op (R.scalar z)) •
      (show Coherence.Sec G (J.pre U.unop) from x) =
    Model.restrict J (Model.onCenterMap J.support (homOfLE (le_top : U.unop ≤ ⊤)))
      (Model.restrictAnalytic J J.support ⊤ (R.scalar z)) •
      (show Coherence.Sec G (J.pre U.unop) from x)
  rw [Model.restrictAnalytic_map]

theorem unit_scalar (J : DefiningIdeal R) (M : Sh R) (z : ℂ) :
    mult M (R.scalar z) ≫ abUnit J M =
      abUnit J M ≫ (pushed J.j).map (mult (sheaf J M) ((object J).scalar z)) := by
  rw [← direct_scalar]
  exact mult_natural (R.scalar z) (unit J M)

theorem restriction_scalar (J : DefiningIdeal R) (M : Sh R) (z : ℂ) :
    (invImage J).map (mult M (R.scalar z)) ≫ restrictionMap J M =
      restrictionMap J M ≫ mult (sheaf J M) ((object J).scalar z) := by
  unfold restrictionMap
  rw [← Category.assoc,← Functor.map_comp,unit_scalar,Functor.map_comp,
    Category.assoc,Category.assoc]
  exact congrArg (fun k => (invImage J).map (abUnit J M) ≫ k)
    ((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} J.j).counit.naturality
      (mult (sheaf J M) ((object J).scalar z)))

abbrev formalModule (J : DefiningIdeal R) (M : Sh R) (q : ℕ) :
    Module ℂ (onFormal J M q) := complexModule (object J).scalar (sheaf J M) q

attribute [local instance] centerModule formalModule

def rhoHatLinear (J : DefiningIdeal R) (M : Sh R) (q : ℕ) :
    onCenter J M q →ₗ[ℂ] onFormal J M q where
  toFun := Sheaf.H.map (restrictionMap J M) q
  map_add' := map_add _
  map_smul' z x := by
    change Sheaf.H.map (restrictionMap J M) q
        (Sheaf.H.map ((invImage J).map (mult M (R.scalar z))) q x) =
      Sheaf.H.map (mult (sheaf J M) ((object J).scalar z)) q
        (Sheaf.H.map (restrictionMap J M) q x)
    rw [← Sheaf.H.map_comp_apply,restriction_scalar]
    exact Sheaf.H.map_comp_apply _ _ x

end JetCohomology
end ANNS.ChapterIV.SteinLimit
