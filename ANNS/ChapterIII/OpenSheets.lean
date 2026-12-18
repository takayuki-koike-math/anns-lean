module

public import ANNS.ChapterIII.SheetChart

/-! # ANNS III.2.42. The preimage is a disjoint union of open subsets with explicit inverse maps -/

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

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace Ramification

namespace ChartOver

variable {I : Type} [TopologicalSpace I] [DiscreteTopology I] {U V : Opens Y} (a : ChartOver F U I)

variable (v : V ≤ U) (i : I)

theorem sheet_union : (⋃ i, (a.sheet v i : Set X)) = F ⁻¹' (V : Set Y) := by
  ext p
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨j,y,rfl⟩
    exact Set.mem_preimage.mpr ((a.restrict_right v j y).symm ▸ y.property)
  intro hp
  let q : F ⁻¹' (U : Set Y) := ⟨p,v hp⟩
  refine ⟨(a.e q).2,⟨F p,hp⟩,?_⟩
  have e : ((⟨F p,v hp⟩ : U),(a.e q).2) = a.e q :=
    Prod.ext (Subtype.ext (a.proj q).symm) rfl
  exact congrArg Subtype.val ((congrArg a.e.symm e).trans (a.e.symm_apply_apply q))

theorem disjoint : Pairwise (fun i j ↦ Disjoint (a.sheet v i : Set X) (a.sheet v j : Set X)) := by
  intro i j h
  apply Set.disjoint_left.mpr
  rintro x ⟨y,rfl⟩ ⟨z,hz⟩
  exact h (a.unique hz.symm)

def onto (p : a.sheet v i) : V := ⟨F p.val,by
  obtain ⟨y,hy⟩ := p.property
  exact ((congrArg F hy.symm).trans (a.restrict_right v i y)).symm ▸ y.property⟩

def sectionAt (y : V) : a.sheet v i := ⟨a.restrict v i y,⟨y,rfl⟩⟩

def sheetEquiv : a.sheet v i ≃ V where
  toFun := a.onto v i
  invFun := a.sectionAt v i
  left_inv := by
    rintro ⟨_,y,rfl⟩
    exact Subtype.ext (congrArg (a.restrict v i) (Subtype.ext (a.restrict_right v i y)))
  right_inv y := Subtype.ext (a.restrict_right v i y)

end ChartOver

end Ramification

end Atlas

end ANNS.ChapterIII.ComplexGeometry
