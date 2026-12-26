module

public import ANNSUedaBridge.JetKernelGerms
public import ANNS.ChapterIII.CechIntrinsicTopology
public import ANNS.ChapterIII.CartanSerreNumber

/-! # ANNS IV.2.27. Linear closed-embedding comparison for the analytic finite quotients -/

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
open Oka.Grauert.Serre


open Oka.Grauert.FiniteComparison

/-- Cohomology of the ambient representative, with its actual complex action. -/
abbrev globalH (M : Sh R) (q : ℕ) := Sheaf.H ((additive R).obj M) q

abbrev globalModule (M : Sh R) (q : ℕ) : Module ℂ (globalH M q) :=
  complexModule R.scalar M q

attribute [local instance] globalModule

/-- The map from inverse-image cohomology to cohomology of the completed
module with the scalar action of the completed ring. -/
def restrictionEquiv (J : DefiningIdeal R) (M : Sh R) (q : ℕ)
    [IsIso (restrictionMap J M)] :
    onCenter J M q ≃ₗ[ℂ] onFormal J M q :=
  LinearEquiv.ofBijective (rhoHatLinear J M q)
    (ConcreteCategory.bijective_of_isIso ((groups J.base q).map (restrictionMap J M)))

def directEquiv (J : DefiningIdeal R) [T2Space J.base] (M : Sh R) (q : ℕ) :
    onFormal J M q ≃ₗ[ℂ] globalH ((Completed.push J).obj (sheaf J M)) q :=
  { cohomology (finiteInclusion J) (completed J M) q with
    map_smul' := by
      intro z x
      have e := Oka.Grauert.FiniteComparison.natural (finiteInclusion J)
        (mult (sheaf J M) ((object J).scalar z)) q x
      change cohomology (finiteInclusion J) (completed J M) q
          (Sheaf.H.map (mult (sheaf J M) ((object J).scalar z)) q x) =
        Sheaf.H.map (mult ((Completed.push J).obj (sheaf J M)) (R.scalar z)) q
          (cohomology (finiteInclusion J) (completed J M) q x)
      rw [direct_scalar]
      exact e }

def globalLinear (f : M ⟶ N) (q : ℕ) : globalH M q →ₗ[ℂ] globalH N q where
  toFun := Sheaf.H.map ((additive R).map f) q
  map_add' := map_add _
  map_smul' z x := by
    let g := (additive R).map f
    change Sheaf.H.map g q (Sheaf.H.map (mult M (R.scalar z)) q x) =
      Sheaf.H.map (mult N (R.scalar z)) q (Sheaf.H.map g q x)
    rw [← Sheaf.H.map_comp_apply,← Sheaf.H.map_comp_apply]
    exact congrArg (fun t => Sheaf.H.map t q x) (mult_natural (R.scalar z) f)

def globalEquiv (f : M ⟶ N) (q : ℕ) (e : IsIso ((additive R).map f)) :
    globalH M q ≃ₗ[ℂ] globalH N q :=
  LinearEquiv.ofBijective (globalLinear f q)
    (ConcreteCategory.bijective_of_isIso ((groups R.space.toTopCat q).map ((additive R).map f)))

def unitEquiv (J : DefiningIdeal R) (M : Sh R) (q : ℕ) [e : IsIso (abUnit J M)] :
    globalH M q ≃ₗ[ℂ] globalH ((Completed.push J).obj (sheaf J M)) q :=
  globalEquiv (unit J M) q e

end JetCohomology
end ANNS.ChapterIV.SteinLimit
