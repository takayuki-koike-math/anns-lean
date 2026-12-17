module

public import ANNS.ChapterII.TopologicalComparisonCochains
public import ANNS.ChapterII.ConstantGluingObstruction
public import ANNS.ChapterIII.AtlasSheaf

/-! # ANNS III.2.18. Locally constant abelian groups and II.3.54. -/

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

open OrderedCech.TopologicalComparison

variable {U : Opens X} {G : Type}

theorem constant_iff (f : U → G) :
    (locallyConstantPredicate (TopCat.of X) G).pred f ↔ IsLocallyConstant f := by
  rw [example_3_54_sections]
  constructor
  · intro h
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro y
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨W,hw,i,hi⟩ := h x
    refine ⟨Subtype.val ⁻¹' (W : Set X),?_,W.isOpen.preimage continuous_subtypeVal,hw⟩
    intro z hz
    exact (hi ⟨z,hz⟩ ⟨x,hw⟩).trans (show f x = y from hx)
  · intro h x
    let s := f ⁻¹' {f x}
    have hs : IsOpen s := IsLocallyConstant.iff_isOpen_fiber.mp h (f x)
    let W : Opens X := ⟨Subtype.val '' s,U.isOpen.isOpenMap_subtypeVal _ hs⟩
    have hw : W ≤ U := by rintro _ ⟨y,_,rfl⟩; exact y.property
    have he (z : W) : f ⟨z.val,hw z.property⟩ = f x := by
      obtain ⟨y,hy,ey⟩ := z.property
      exact (congrArg f (show (⟨z.val,hw z.property⟩ : U) = y from Subtype.ext ey.symm)).trans hy
    exact ⟨W,⟨x,rfl,rfl⟩,homOfLE hw,fun y z ↦ (he y).trans (he z).symm⟩

def constantIso (X G : Type) [TopologicalSpace X] [AddCommGroup G] :
    (example_3_54_local (TopCat.of X) G).obj ≅
      (GX (TopCat.of X) G).obj ⋙ forget AddCommGrpCat.{0} :=
  NatIso.ofComponents (fun U ↦ Equiv.toIso
    (Equiv.subtypeEquivRight (fun f : U.unop → G ↦ constant_iff f)))
    (by intro U V i; rfl)

end ANNS.ChapterIII.ComplexGeometry
