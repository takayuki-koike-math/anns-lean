module

public import ANNSUeda.Normal

/-! # ANNS IV.8.13. The conormal unitary presentation obtained from the order-one congruence. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


variable [T2Space X]
open Ueda.Manuscript (surfaceCartanCore_from_anns)
variable (hs : Smooth C) (hc : IsCompact C)

open Conormal TopologicalSpace
namespace System
variable {J : Type} {Ω : Set X} (A : System C J Ω)

abbrev W (i : J) : Opens C := Conormal.centerOpen C (A.domain i) (A.isOpen i)
abbrev center := A.flat.onCenter A.domain C

def rep (i : J) : Representative (E := ℂ × ℂ) C (A.W i) where
  domain := A.domain i
  isOpen := A.isOpen i
  contains q := q.property
  func := A.coord i
  holomorphic := A.holomorphic i
  vanishes q h := (A.zero_iff i q h.2).mpr h.1

def frame (i : J) : Frame (E := ℂ × ℂ) C (A.W i) :=
  Frame.ofRegularRepresentative (A.rep i)
    (fun q => A.generates i q.val ⟨q.val.property,q.property⟩)
    (fun q => cancel_germ (empty hs hc) A.toCover i q.val q.property)

def equations (p : C) : PrincipalEquationAt (E := ℂ × ℂ) C p :=
  ((surfaceCartanCore_from_anns X).cartier C (hs.reduced hc.isClosed) p).some.toPrincipal

def basis : NaturalBasis (E := ℂ × ℂ) C A.W :=
  framesNaturalBasis (frame hs hc A) (equations hs hc)

theorem change (ha : A.Order 1) (i j : J) (p : C) (hi : p ∈ A.W i) (hj : p ∈ A.W j) :
    ((basis hs hc A).generator i).val ⟨p,hi⟩ =
      Ideal.Quotient.mk (ideal C p.val) (scalar p.val (A.transition i j p.val)) •
        ((basis hs hc A).generator j).val ⟨p,hj⟩ := by
  rw [basis,framesNaturalBasis_generator,framesNaturalBasis_generator]
  exact ((conormal_transition_iff (ideal C p.val)
    ⟨_,germ_mem A.toCover i p.val ⟨p.property,hi⟩⟩
    ⟨_,germ_mem A.toCover j p.val ⟨p.property,hj⟩⟩ (scalar p.val (A.transition i j p.val))).mpr
    (ha i j p.val ⟨p.property,hi,hj⟩)).symm

def conormalFrame (ha : A.Order 1) :
    UnitarySheafPresentation C A.domain A.isOpen (moduleSheaf (E := ℂ × ℂ) C) where
  covers := A.covers
  transition := A.center
  basis := basis hs hc A
  change i j := by
    let U := A.W i ⊓ A.W j
    let c := (OrdinaryGluing.lcUnit C U (A.center.val i j)).val
    refine ⟨c,?_,?_⟩
    · intro p
      rw [A.center.toComplex_on _ i j p.val p.property.1 p.property.2]
      rfl
    change sectionRestriction C (homOfLE (show U ≤ A.W i from inf_le_left))
        ((basis hs hc A).generator i) =
      c • sectionRestriction C (homOfLE (show U ≤ A.W j from inf_le_right))
        ((basis hs hc A).generator j)
    apply Subtype.ext
    funext p
    exact change hs hc A ha i j p.val p.property.1 p.property.2

end System

end
end ANNS.ChapterIV.SmoothCurve
