module

public import ANNS.ChapterIII.CechLadderFrechet

/-! # ANNS III.2.161, (218). Two actual quotient topologies compared by a span -/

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

variable [T2Space X] [SigmaCompactSpace X]
attribute [local instance] ANNS.ChapterII.sections_additive ANNS.ChapterII.OrderedCech.has_ext

attribute [local instance] zUniform zScalar
open ANNS.ChapterIII.DolbeaultQuotient
variable (ρ : Refinement (X:=TopCat.of X) U V)

theorem topology_of_lifts [Countable ι] [Countable κ] (u : Leray (ab F) U)
    (R : ZC h F U q → Witness D p κ → ZD D p q → Prop)
    (linear : Condition (fun z : ZC h F U q × Witness D p κ × ZD D p q =>
      R z.1 z.2.1 z.2.2))
    (onto : ∀ z, ∃ B x, R z B x) (sign : ℤ)
    (agree : ∀ z B x, R z B x → classC h q u z = classD b C D q (sign • x)) :
    byForms b C D q = CoherentCech.intrinsic h F.coherent q := by
  have ⟨_,_,_,_,_,_⟩ := zc_frechet (F:=F) h q U
  have ⟨_,_,_,_,_,_⟩ := zd_frechet (p:=p) D q
  let _ : Module ℝ (ZC h F U q) := Module.compHom _ Complex.ofRealHom
  let _ : IsScalarTower ℝ ℂ (ZC h F U q) :=
    ⟨fun r z x => mul_smul (r:ℂ) z x⟩
  let _ := CoherentCech.intrinsic h F.coherent q
  have h₁ := (classC_quotient (F:=F) h q u).eq_coinduced
  have sp := (classC_quotient (F:=F) h q u).surjective
  let _ := byForms b C D q
  have h₂ := (classD_quotient b C D q).eq_coinduced
  exact h₂.trans ((SectionTopology.Cech.topology_of_relation (classC h q u) (classD b C D q)
    sp R sign linear onto agree (prior D q) (classD_iff b C D q)).symm.trans h₁.symm)

end DolbeaultTopology

end ANNS.ChapterIII.ComplexGeometry
