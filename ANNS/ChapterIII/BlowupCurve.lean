module

public import ANNS.ChapterIII.BlowupHypersurface

/-! # ANNS III.2.15. In dimension one the blow-up map itself is an isomorphism. -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas
open scoped LinearAlgebra.Projectivization

namespace PointBlowup

variable {A : Atlas X} {p : X}

namespace Center

variable (c : Center A p n)

open Tautological

variable [T1Space X]

theorem injective_curve (a : Center A p 0) : Function.Injective a.proj := by
  intro z w he
  by_cases h : a.proj z = p
  · obtain ⟨l,rfl⟩ : z ∈ Set.range a.exceptional := by rw [← a.over_center]; exact h
    obtain ⟨k,rfl⟩ : w ∈ Set.range a.exceptional := by rw [← a.over_center]; exact he.symm.trans h
    let := ProjectiveAtlas.zero_point
    exact congrArg a.exceptional (Subsingleton.elim l k)
  exact a.outer.injOn (a.in_outer.mpr h) (a.in_outer.mpr (he ▸ h)) he

def curveIso (a : Center A p 0) : a.atlas.Biholo A where
  e := {
    toFun := a.proj
    invFun := a.outer.symm
    left_inv z := a.injective_curve (a.proj_outer _)
    right_inv := a.proj_outer }
  hol := a.regular
  inv x := by
    change A.RegularAt a.atlas a.outer.symm x
    by_cases h : x = p
    · subst x
      have ht : ∀ᶠ y in 𝓝 p, a.outer.symm y ∈ a.inner.source :=
        (a.e.open_source.eventually_mem a.mem).mono fun y hy ↦
          a.in_inner.mpr (by rwa [a.proj_outer])
      apply (a.cover.into_patch (i := true) ht.self_of_nhds ht).mpr
      let d := Tautological.curveIso (basis 0)
      apply ((d.inv _).comp ((via_regular (basis 0)).mpr (a.good a.mem))).congr
      apply Eventually.of_forall
      intro y
      apply d.e.injective
      change d.e (d.e.symm (a.e y)) = beta (basis 0) (a.inner (a.outer.symm y))
      rw [d.e.apply_symm_apply,a.chart_proj,a.proj_outer]
    exact a.lift_outside h

end Center

end PointBlowup

end ANNS.ChapterIII.ComplexGeometry
