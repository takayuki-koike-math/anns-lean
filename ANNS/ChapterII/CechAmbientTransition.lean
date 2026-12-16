module

public import ANNS.ChapterII.CechAmbientEquiv

/-! # ANNS II.3.118. The transition on a pair of stages is the Ext restriction. -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

namespace Along

variable {F : AbSheaf X} {Z : Set X}

open Trace FrechetCech
variable {U : ι → Opens X} {V : κ → Opens X}
    [SectionSpaces F] [T2Space (TopCat.of ((iSup U : Opens X) : Set X))]
    [ParacompactSpace (TopCat.of ((iSup U : Opens X) : Set X))]
    [T2Space (TopCat.of ((iSup V : Opens X) : Set X))]
    [ParacompactSpace (TopCat.of ((iSup V : Opens X) : Set X))]

/-- The transition induced by a refinement, in the original ambient Ext groups. -/
theorem remark_3_118_ext (hu : OnUnion F U) (hv : OnUnion F V)
    (n : ℕ) (r : Refinement U V) (x : Q F U n) :
    ambientEquiv hv n (cechEquiv F V n (pullQ F r n x)) =
      restriction (union_le r) (ambientEquiv hu n (cechEquiv F U n x)) := by
  rw [cechEquiv_pull,ambientEquiv_refine hu hv]

omit [T2Space (TopCat.of ((iSup V : Opens X) : Set X))]
    [ParacompactSpace (TopCat.of ((iSup V : Opens X) : Set X))] in
theorem open_theta (hu : OnUnion F U) (n : ℕ) (x : Q F U n) :
    theta (V := iSup U) (Z := (iSup U : Opens X)) (Set.Subset.refl _) F n
      (ambientEquiv hu n (cechEquiv F U n x)) = unionHomeo hu n x :=
  ambientEquiv_theta hu _

/-- The continuous linear transition on open cohomology is the sheaf restriction. -/
theorem remark_3_118_transition (hu : OnUnion F U) (hv : OnUnion F V)
    (n : ℕ) (r : Refinement U V) (y : ambient F (iSup U) n) :
    openRestriction hu hv n r
        (theta (V := iSup U) (Z := (iSup U : Opens X)) (Set.Subset.refl _) F n y) =
      theta (V := iSup V) (Z := (iSup V : Opens X)) (Set.Subset.refl _) F n
        (restriction (union_le r) y) := by
  obtain ⟨a,rfl⟩ := (ambientEquiv hu n).surjective y
  obtain ⟨x,rfl⟩ := (cechEquiv F U n).surjective a
  rw [← remark_3_118_ext hu hv n r,open_theta,open_theta,openRestriction_apply]

end Along

end Comparison

end OrderedCech

end ANNS.ChapterII
