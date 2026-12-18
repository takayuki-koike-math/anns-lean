module

public import Oka.BundleMapResidueKernel
public import Oka.LeraySectionSupport

/-! Residue tests for zero, epimorphisms, and isomorphisms between finite locally free sheaves. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.BundleMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 330000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Tensor StalkRing LocalRank RegularSequence CategoryTheory.Limits Cohomology.FibreMap
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q n r : ℕ}
attribute [local instance] StalkModule.structureAt Projection.pull_additive
variable {C : ShortComplex (SheafOfModules.{0} Y.R)}
variable {v : P ⟶ Q} {w : A ⟶ B}

theorem zero_of_residue (m : P.IsFiniteType)
    (h : ∀ y : Y, IsZero ((residueFunctor y).obj P)) : IsZero P := by
  rw [Leray.zero_support]
  refine eq_empty_of_forall_notMem fun y => (LocalRank.size_zero Y.T Y.scalars P y
    Y.atlas (RingHom.ext Y.reduce_constant) m).mp ?_
  let _ : Subsingleton (LocalRank.space Y.T Y.scalars P y) :=
    ModuleCat.isZero_iff_subsingleton.mp (h y)
  exact Module.finrank_zero_of_subsingleton

theorem epi_of_residue (m : P.IsFiniteType) (n : Coherent Y.R Q)
    (h : ∀ y : Y, Epi ((residueFunctor y).map v)) : Epi v := by
  have z : IsZero (cokernel v) := by
    refine zero_of_residue (Y := Y) (cokernel_coherent v m n).1 fun y => ?_
    exact (isZero_cokernel_of_epi ((residueFunctor y).map v)).of_iso
      (PreservesCokernel.iso (residueFunctor y) v)
  exact Abelian.epi_of_cokernel_π_eq_zero v (z.eq_of_tgt _ _)

theorem FiniteLocallyFree.of_zero (m : Coherent Y.R P) (h : IsZero P) :
    FiniteLocallyFree (Y := Y) P := by
  refine ⟨m,fun y => ?_⟩
  have := Principal.off_stalk Y.scalars y (L := P)
    (by rw [Leray.zero_support.mp h]; exact notMem_empty _)
  exact (inferInstance : Module.Free (Y.LocalRing y) (G Y.scalars P y))

theorem ConstantRank.mono_of_residue (t : ConstantRank (Y := Y) v)
    (h : ∀ y : Y, Mono ((residueFunctor y).map v)) : Mono v := by
  have z : IsZero (kernel v) := by
    refine zero_of_residue (Y := Y) t.kernel_free.coherent.1 fun y => ?_
    exact (isZero_kernel_of_mono ((residueFunctor y).map v)).of_iso (t.residueKernelIso y)
  exact Abelian.mono_of_kernel_ι_eq_zero v (z.eq_of_src _ _)

theorem iso_iff_residue (m : FiniteLocallyFree (Y := Y) P) (n : FiniteLocallyFree (Y := Y) Q) :
    IsIso v ↔ ∀ y : Y, IsIso ((residueFunctor y).map v) := by
  refine ⟨fun _ _ => inferInstance,fun h => ?_⟩
  have := epi_of_residue (v := v) m.coherent.1 n.coherent (fun _ => inferInstance)
  have t : ConstantRank (Y := Y) v :=
    ⟨m,n,FiniteLocallyFree.of_zero (cokernel_coherent v m.coherent.1 n.coherent)
      (isZero_cokernel_of_epi v)⟩
  have := t.mono_of_residue (fun _ => inferInstance)
  exact isIso_of_mono_of_epi _
end Oka.Grauert.AnalyticSpace.BundleMap
