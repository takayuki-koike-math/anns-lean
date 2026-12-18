module

public import ANNS.ChapterIII.SupportEquations
public import ANNS.ChapterII.SheafModuleCriteria

/-! # ANNS III.2.28. Support is the locus of nonzero stalks of the module quotient -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace DefiningIdeal

variable (J : DefiningIdeal R)

theorem surjective_iff (x : R.space) :
    Function.Surjective (stalkMap (X := R.space.toTopCat) (structureSheaf R) x J.sub.ι) ↔
      J.atPoint x = ⊤ := by
  let e := unitStalk (structureSheaf R) x
  let g := forgetStalk R x
  constructor
  · intro h
    apply eq_top_iff.mpr
    intro z _
    obtain ⟨a,ha⟩ := h (e (g z))
    exact ⟨a,(congrArg e.symm ha).trans (e.symm_apply_apply _)⟩
  intro h z
  have hm : g.symm (e.symm z) ∈ J.atPoint x := by rw [h]; exact Submodule.mem_top
  obtain ⟨a,ha⟩ := hm
  exact ⟨a,e.symm.injective (ha.trans (g.apply_symm_apply _))⟩

theorem quotient_zero (x : R.space) :
    Subsingleton (fiber (cokernel J.sub.ι) x) ↔ J.atPoint x = ⊤ := by
  let F := stalkFunctor (X := R.space.toTopCat) (structureSheaf R) x
  let e := cokernelStalkIso (X := R.space.toTopCat) (structureSheaf R) J.sub.ι x
  change Subsingleton (F.obj (cokernel J.sub.ι)) ↔ _
  rw [← ModuleCat.isZero_iff_subsingleton,← J.surjective_iff,
    ← ModuleCat.epi_iff_surjective]
  change IsZero (F.obj (cokernel J.sub.ι)) ↔ Epi (F.map J.sub.ι)
  rw [Preadditive.epi_iff_isZero_cokernel]
  exact ⟨fun h ↦ h.of_iso e.symm,fun h ↦ h.of_iso e⟩

theorem support_eq : J.support = {x | Nontrivial (fiber (cokernel J.sub.ι) x)} := by
  ext x
  simp only [mem_support,ne_eq,← J.quotient_zero,not_subsingleton_iff_nontrivial,mem_ofPred_eq]

theorem analytic_support {Y : Type} [TopologicalSpace Y] (A : Atlas Y)
    (K : DefiningIdeal A.object) (h : LocallyFinitelyGenerated K.asModule) : A.AnalyticSubset K.support := by
  rw [Atlas.definition_2_27]
  intro p
  obtain ⟨V,hp,r,s,hs⟩ := h p
  refine ⟨V,hp,r,fun i ↦ (s i).val,fun y ↦ (K.support_eqns s hs y).trans ?_⟩
  exact forall_congr' fun i ↦ iff_of_eq (congrArg (· = 0) (Atlas.value (A := A) (s i).val y))

end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry
