module

public import ANNS.ChapterIII.CechLadderOutput
public import ANNS.ChapterIII.CechTopologyRelation

/-! # ANNS III.2.161, (218). Fréchet properties of the two spaces of cocycles -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace DolbeaultTopology

open Atlas HolBundle HolBundle.Presentation Dolbeault AnalyticGeometry
open ANNS.NonnegativeCohomology
open ANNS.ChapterII.Ringed.Descent.Frame
open scoped CousinData.Vector Bundle
variable {A : Atlas X} {x : X} {r s p q l : ℕ}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2150000


open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open CartanSerre (scalarModule cohomology)
open FormTopology
variable {E : Object A r} {F : Object A s}
variable (b : A.Pure n) (C : E.data.Encoding F.data p) (D : Cover E.data)
variable (h : IsComplexSpace A.object) (q : ℕ)

open Bidegree
open Oka.Transfer
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech
variable {ι κ : Type} {U : ι → Opens X} {V : κ → Opens X} {W T : Opens X}

open ANNS.ChapterIII.CechLadder
attribute [local instance] topologySec scalarSec
variable [AddCommGroup Y] [Module ℂ Y]

open LocalDeRham
variable {i j : ℕ}
set_option maxHeartbeats 3250000

attribute [local instance] zUniform zScalar

open SectionTopology.Cech in
theorem model_frechet {Z : Oka.Grauert.AnalyticSpace} (M : SheafOfModules.{0} Z.R)
    [Models (X:=Z) M] [Countable ι] (U : ι → Opens Z) (q : ℕ) :
    let T := ↥(Cycles (X:=Z) M U q)
    IsUniformAddGroup T ∧ CompleteSpace T ∧ FirstCountableTopology T ∧
      T2Space T ∧ ContinuousSMul ℂ T ∧ PolynormableSpace ℂ T := by
  let S := outgoing (X:=Z) M U q
  exact ⟨S.ker.toAddSubgroup.isUniformAddGroup,S.isClosed_ker.completeSpace_coe,
    Topology.IsInducing.firstCountableTopology (f := S.ker.subtype) .subtypeVal,
    inferInstance,inferInstance,inferInstance⟩

theorem zc_frechet [Countable ι] (U : ι → Opens X) :
    let T := ↥(ZC h F U q)
    IsUniformAddGroup T ∧ CompleteSpace T ∧ FirstCountableTopology T ∧
      T2Space T ∧ ContinuousSMul ℂ T ∧ PolynormableSpace ℂ T :=
  let _ := CoherentCech.models h F.coherent
  model_frechet (Z:=OkaSpace.analytic h) F.sheaf U q

theorem zd_frechet :
    let T := ↥(ZD D p q)
    IsUniformAddGroup T ∧ CompleteSpace T ∧ FirstCountableTopology T ∧
      T2Space T ∧ ContinuousSMul ℂ T ∧ PolynormableSpace ℂ T := by
  let S := D.differential p q
  exact ⟨S.ker.toAddSubgroup.isUniformAddGroup,S.isClosed_ker.completeSpace_coe,
    Topology.IsInducing.firstCountableTopology (f := S.ker.subtype) .subtypeVal,
    inferInstance,inferInstance,inferInstance⟩

end DolbeaultTopology

end ANNS.ChapterIII.ComplexGeometry
