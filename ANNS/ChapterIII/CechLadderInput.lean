module

public import ANNS.ChapterIII.CechLadderReading

/-! # ANNS III.2.161, (218). Continuous inputs on a refined cover -/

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

abbrev ZC (F : Object A s) (U : ι → Opens X) (q : ℕ) :=
  CoherentCech.Cycles h F.coherent U q

abbrev ZD (D : Cover E.data) (p q : ℕ) :=
  cycles (DolbeaultQuotient.delta (D.differential p)) q

abbrev modelUniform {Z : Oka.Grauert.AnalyticSpace} (M : SheafOfModules.{0} Z.R)
    [SectionTopology.Cech.Models (X:=Z) M] (U : ι → Opens Z) (q : ℕ) :
    UniformSpace (SectionTopology.Cech.Cycles (X:=Z) M U q) := inferInstance

local instance zUniform : UniformSpace (ZC h F U q) :=
  let _ := CoherentCech.models h F.coherent
  modelUniform (Z:=OkaSpace.analytic h) F.sheaf U q

local instance zScalar : Module ℂ (ZC h F U q) :=
  let _ := CoherentCech.models h F.coherent
  inferInstanceAs (Module ℂ (SectionTopology.Cech.Cycles (X:=OkaSpace.analytic h) F.sheaf U q))

variable (ρ : Refinement (X:=TopCat.of X) U V)

def refined (ρ : Refinement (X:=TopCat.of X) U V)
    (t : Fin (q+1) → κ) : ZC h F U q →L[ℂ] HolSec h F (cut V t) := by
  let _ := CoherentCech.models h F.coherent
  let M := OkaSpace.analytic h
  let L := SectionTopology.Cech.restriction (X:=M) F.sheaf ρ q
  exact
    { toFun := fun z => L z.val t
      map_add' := fun a b => congrFun (map_add L a.val b.val) t
      map_smul' := fun k a => congrFun (map_smul L k a.val) t
      cont := (continuous_apply t).comp (L.continuous.comp continuous_subtypeVal) }

def refinedFamily (z : ZC h F U q) : Family h F V q := fun t => refined h q ρ t z

abbrev ab (F : Object A s) := CoherentCech.sheaf (R:=A.object) F.sheaf

theorem pull_refined (z : ZC h F U q) :
    pull (ab F).obj ρ q z.val = refinedFamily h q ρ z := rfl

theorem refined_closed (z : ZC h F U q) :
    OrderedCech.Comparison.d (ab F) V q (refinedFamily h q ρ z) = 0 := by
  rw [← pull_refined, d_pull]
  have e : OrderedCech.Comparison.d (ab F) U q z.val = 0 := z.property
  rw [e,map_zero]

def classC (u : Leray (ab F) U) (z : ZC h F U q) : cohomology A.object F.sheaf q :=
  CoherentCech.derived h F.coherent u q (CoherentCech.classOfCycle h F.coherent U q z)

theorem classC_quotient [Countable ι] (u : Leray (ab F) U) :
    let _ := CoherentCech.intrinsic h F.coherent q
    Topology.IsQuotientMap (classC h q u) :=
  CoherentCech.formula_218 h F.coherent q u

end DolbeaultTopology

end ANNS.ChapterIII.ComplexGeometry
