module

public import ANNS.ChapterIII.CechDolbeaultZero
public import ANNS.ChapterIII.CechDolbeaultPositive
public import ANNS.ChapterIII.OmegaDolbeault
public import ANNS.ChapterIII.SectionDolbeault
public import ANNS.ChapterIII.ComplexModels

/-! # ANNS III.2.161, (218). Agreement for every bidegree and every finite rank -/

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

omit [T2Space X] [SigmaCompactSpace X] in
theorem countable_leray (F : Object A s) (h : IsComplexSpace A.object) :
    ∃ (ι : Type) (_ : Countable ι) (U : ι → Opens X), Leray (ab F) U := by
  let _ := CoherentCech.models h F.coherent
  let Z := OkaSpace.analytic h
  let P := FiberExpansion.UnionOne.chosen (X:=Z) ⊤
  exact ⟨P.Key,P.small,P.opens,SectionTopology.Cech.leray_family (X:=Z) F.sheaf P⟩

/-- The unreduced quotients are identified on II.3.61 by the actual
    Čech and Dolbeault isomorphisms. The space need not be Hausdorff. -/
theorem remark_2_161 :
    byForms b C D q = CoherentCech.intrinsic h F.coherent q := by
  let _ := b.charted
  let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (ComplexTangent.H n) X
  let _ : SecondCountableTopology X := h.countable
  obtain ⟨ι,t,U,u⟩ := countable_leray F h
  obtain ⟨κ,m,V,ρ,v,hr⟩ := CechLadder.exists_shrinking (X:=TopCat.of X) (U:=U) u.1
  cases q with
  | zero => exact zero b C D h u v ρ
  | succ q => exact positive b C D h q ρ u v hr

theorem manifoldSpace (b : A.Pure n) : IsComplexSpace A.object := by
  let _ := b.charted
  let _ : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (ComplexTangent.H n) X
  exact example_2_31_i A.manifold

theorem functions :
    byForms b (F:=E) E.data.functionEncoding D q =
      CoherentCech.intrinsic (manifoldSpace b) E.coherent q :=
  remark_2_161 b E.data.functionEncoding D (manifoldSpace b) q

theorem omega (p : ℕ) :
    byForms b (F:=Tangent.valued b p E) (Tangent.omegaEncoding b p E) D q =
      CoherentCech.intrinsic (manifoldSpace b) (Tangent.valued b p E).coherent q :=
  remark_2_161 b (Tangent.omegaEncoding b p E) D (manifoldSpace b) q

end DolbeaultTopology

end ANNS.ChapterIII.ComplexGeometry
