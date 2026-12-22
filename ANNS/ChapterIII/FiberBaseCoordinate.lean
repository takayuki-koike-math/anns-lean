module

public import ANNS.ChapterIII.FiberBaseTopology
public import ANNS.ChapterIII.FiberScalarEdges

/-! # ANNS III.2.209. A coordinate on H¹(Y,O) and one cocycle lifting its unit. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2370000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Scalar

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6000
open Set Function Filter Topology ComplexGeometry ComplexGeometry.AnalyticGeometry
open ANNS.ChapterII.Ringed ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology Topology
variable {Y : Type} [TopologicalSpace Y] (L : ComplexGeometry.Atlas Y)
variable (S : IsComplexSpace L.object)
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {I J : Type} {U : I → Opens Y} {V : J → Opens Y}
variable {W Z : Opens Y} {x : Y} {i j k : I}
open Oka.Grauert.AnalyticSpace
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] models

open ANNS.NonnegativeCohomology
variable (l : OrderedCech.Leray (ab L S) U)

structure BasisOne (L : ComplexGeometry.Atlas Y) (S : IsComplexSpace L.object)
    {I : Type} {U : I → Opens Y} (l : OrderedCech.Leray (ab L S) U) where
  basis : GlobalOne L ≃L[ℂ] ℂ
  generator : cycles L S U
  normalized : basis (globalClass L S l generator) = 1

theorem exists_basis (f : FiniteDimensional ℂ (GlobalOne L))
    (e : Module.finrank ℂ (GlobalOne L) = 1) : Nonempty (BasisOne L S l) := by
  let a : GlobalOne L ≃L[ℂ] ℂ :=
    (LinearEquiv.ofFinrankEq _ _ (e.trans (Module.finrank_self ℂ).symm)).toContinuousLinearEquiv
  obtain ⟨w,hw⟩ := globalClass_onto L S l (a.symm 1)
  exact ⟨a,w,by rw [hw,a.apply_symm_apply]⟩

namespace BasisOne
variable {L S l} (g : BasisOne L S l)

def coord : cycles L S U →ₗ[ℂ] ℂ :=
  g.basis.toLinearEquiv.toLinearMap.comp (globalClass L S l)

theorem unit : g.coord g.generator = 1 := g.normalized

include g in
theorem finite : FiniteDimensional ℂ (GlobalOne L) :=
  FiniteDimensional.of_injective g.basis.toLinearEquiv.toLinearMap g.basis.injective

theorem coord_continuous [Countable I] :
    let _ := cycleTopology L S U
    Continuous g.coord := by
  let _ := cycleTopology L S U
  let := g.finite
  exact g.basis.continuous.comp (globalClass_continuous L S l)

theorem eq (z w : cycles L S U) :
    g.coord z = g.coord w ↔ globalClass L S l z = globalClass L S l w :=
  g.basis.injective.eq_iff

theorem zero (z : cycles L S U) :
    g.coord z = 0 ↔ ∃ v, differential L S U 0 v = z.val :=
  (map_eq_zero_iff g.basis g.basis.injective).trans (globalClass_zero L S l z)

theorem solve (z : cycles L S U) (c : ℂ) :
    g.coord z = c ↔ ∃ v, differential L S U 0 v = z.val - (c • g.generator).val := by
  rw [← globalClass_eq L S l,← g.eq,map_smul,g.unit,smul_eq_mul,mul_one]

end BasisOne

end ANNS.ChapterIII.FiberExpansion.Scalar

