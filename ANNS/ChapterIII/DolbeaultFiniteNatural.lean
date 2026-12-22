module

public import ANNS.ChapterIII.CechIntrinsicTopology
public import ANNS.ChapterIII.SerreSheafTopology
public import ANNS.ChapterIII.BundleCoherence
public import ANNS.ChapterIII.DolbeaultQuotientTopology

/-! # ANNS III.2.161, (218). Finite-dimensional comparison on a possibly open manifold -/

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

/-- The two topologies in III.2.161 live on the *same* group II.3.61. -/
@[instance_reducible] def byForms :
    TopologicalSpace (cohomology A.object F.sheaf q) :=
  let _ : Module ℂ (cohomology A.object F.sheaf q) := scalarModule F.sheaf A.object.scalar q
  TopologicalSpace.induced ((D.algebraic p q).trans (sheafComparison b C q)).symm inferInstance

def fromForms :
    let _ : Module ℂ (cohomology A.object F.sheaf q) := scalarModule F.sheaf A.object.scalar q
    let _ := byForms b C D q
    D.topDol p q ≃L[ℂ] cohomology A.object F.sheaf q := by
  let _ : Module ℂ (cohomology A.object F.sheaf q) := scalarModule F.sheaf A.object.scalar q
  let _ := byForms b C D q
  let e : D.topDol p q ≃ₗ[ℂ] cohomology A.object F.sheaf q := (D.algebraic p q).trans (sheafComparison b C q)
  exact ⟨e,continuous_induced_rng.mpr
    (continuous_id.congr fun x => (e.symm_apply_apply x).symm),continuous_induced_dom⟩

theorem finite_dimension :
    let _ : Module ℂ (cohomology A.object F.sheaf q) := scalarModule F.sheaf A.object.scalar q
    FiniteDimensional ℂ (cohomology A.object F.sheaf q) →
      byForms b C D q = CoherentCech.intrinsic h F.coherent q := by
  let _ : Module ℂ (cohomology A.object F.sheaf q) := scalarModule F.sheaf A.object.scalar q
  dsimp only
  intro fin
  rw [CoherentCech.finite_eq h F.coherent q fin]
  let _ := CartanSerre.topology (R:=A.object) F.sheaf q
  let _ : IsModuleTopology ℂ (cohomology A.object F.sheaf q) := ⟨rfl⟩
  let e : D.topDol p q ≃ₗ[ℂ] cohomology A.object F.sheaf q := (D.algebraic p q).trans (sheafComparison b C q)
  have := Module.Finite.equiv e.symm
  have := D.finite_hausdorff p q
  have := CartanSerre.module_hausdorff (cohomology A.object F.sheaf q)
  let _ : IsTopologicalAddGroup (cohomology A.object F.sheaf q) :=
    inferInstanceAs (IsTopologicalAddGroup (Serre.Group A F.sheaf q))
  exact e.toContinuousLinearEquiv.symm.toHomeomorph.isInducing.eq_induced.symm

theorem compact [CompactSpace X] :
    byForms b C D q = CoherentCech.intrinsic h F.coherent q :=
  let _ : CompactSpace A.object.space := inferInstanceAs (CompactSpace X)
  finite_dimension b C D h q (CoherentCech.finite_hausdorff h F.coherent q).1

end DolbeaultTopology

end ANNS.ChapterIII.ComplexGeometry
