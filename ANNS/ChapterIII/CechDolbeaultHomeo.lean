module

public import ANNS.ChapterIII.CechDolbeaultAgreement

/-! # ANNS III.2.161, (218). The comparison homeomorphism and Hausdorffness -/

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
variable [T2Space X] [SigmaCompactSpace X] {E : Object A r} {F : Object A s}
variable (b : A.Pure n) (C : E.data.Encoding F.data p) (D : Cover E.data)
variable (h : IsComplexSpace A.object) (q : ℕ)

/-- The Dolbeault isomorphism of III.2.116 with the topology of (218). -/
def derivedHomeo :
    let _ : Module ℂ (cohomology A.object F.sheaf q) := scalarModule F.sheaf A.object.scalar q
    let _ := CoherentCech.intrinsic h F.coherent q
    D.topDol p q ≃L[ℂ] cohomology A.object F.sheaf q := by
  let _ : Module ℂ (cohomology A.object F.sheaf q) := scalarModule F.sheaf A.object.scalar q
  let _ := CoherentCech.intrinsic h F.coherent q
  refine ⟨(D.algebraic p q).trans (sheafComparison b C q),?_,?_⟩
  · rw [← remark_2_161 b C D h q]
    let _ := byForms b C D q
    exact (fromForms b C D q).continuous
  · rw [← remark_2_161 b C D h q]
    let _ := byForms b C D q
    exact (fromForms b C D q).symm.continuous

variable {ι : Type} {U : ι → Opens X} [Countable ι]
variable (u : Leray (ab F) U)

def comparison (u : Leray (ab F) U) :
    let _ := CoherentCech.scalars h F.coherent U q
    let _ := CoherentCech.topology h F.coherent U q
    CoherentCech.Classes h F.coherent U q ≃L[ℂ] D.topDol p q := by
  let _ : Module ℂ (cohomology A.object F.sheaf q) := scalarModule F.sheaf A.object.scalar q
  let _ := CoherentCech.intrinsic h F.coherent q
  let _ := CoherentCech.scalars h F.coherent U q
  let _ := CoherentCech.topology h F.coherent U q
  exact (CoherentCech.lerayHomeo h F.coherent q u).trans (derivedHomeo b C D h q).symm

theorem comparison_class (z : CoherentCech.Classes h F.coherent U q) :
    sheafComparison b C q (D.algebraic p q (comparison b C D h q u z)) =
      CoherentCech.derived h F.coherent u q z := by
  let _ : Module ℂ (cohomology A.object F.sheaf q) := scalarModule F.sheaf A.object.scalar q
  let _ := CoherentCech.intrinsic h F.coherent q
  exact (derivedHomeo b C D h q).apply_symm_apply _

include b C u in
theorem hausdorff_iff :
    let _ := CoherentCech.topology h F.coherent U q
    T2Space (CoherentCech.Classes h F.coherent U q) ↔ T2Space (D.topDol p q) := by
  let _ := CoherentCech.topology h F.coherent U q
  let _ := CoherentCech.scalars h F.coherent U q
  let e := (comparison b C D h q u).toHomeomorph
  exact ⟨fun _ => e.symm.isEmbedding.t2Space,fun _ => e.isEmbedding.t2Space⟩

include b C u in
theorem not_finite_of_nonhausdorff :
    let _ := CoherentCech.topology h F.coherent U q
    let _ := CoherentCech.scalars h F.coherent U q
    ¬ T2Space (CoherentCech.Classes h F.coherent U q) →
      ¬ FiniteDimensional ℂ (CoherentCech.Classes h F.coherent U q) ∧
      ¬ FiniteDimensional ℂ (D.topDol p q) := by
  let _ := CoherentCech.topology h F.coherent U q
  let _ := CoherentCech.scalars h F.coherent U q
  dsimp only
  intro ne
  have nf : ¬ FiniteDimensional ℂ (D.topDol p q) := fun _ =>
    ne ((hausdorff_iff b C D h q u).mpr (D.finite_hausdorff p q))
  exact ⟨fun _ => nf (Module.Finite.equiv (comparison b C D h q u).toLinearEquiv),nf⟩

end DolbeaultTopology

end ANNS.ChapterIII.ComplexGeometry
