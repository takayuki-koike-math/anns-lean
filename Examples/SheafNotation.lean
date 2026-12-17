import ANNS.ChapterIII.SheafNotation

noncomputable section

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry
open scoped Manifold ContDiff Topology Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {n m : ℕ}

open TopologicalSpace CategoryTheory CategoryTheory.Limits
open HolBundle Bidegree Bidegree.WithFrame

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096


open Opposite ANNS.ChapterII.Ringed

variable (U : Opens X)

example (s : A.Ring U) : IsUnit s ↔ ∀ x : U, s.val x ≠ 0 :=
  Atlas.isUnit_iff s

example {T : Opens X} (h : T ≤ U) (s : A.units.obj.obj (op U)) (y : T) :
    (A.unitsEquiv T (A.units.obj.map (homOfLE h).op s)).toMul.val.val y =
      (A.unitsEquiv U s).toMul.val.val ⟨y,h y.property⟩ :=
  Atlas.units_restrict h s y

example (x : X) :
    A.idealStalk {x} x = IsLocalRing.maximalIdeal (LocalRing A.object x) :=
  A.pointIdeal_stalk x

example [T1Space X] {x y : X} (h : x ≠ y) : A.idealStalk {y} x = ⊤ :=
  A.pointIdeal_stalk_off h

example (b : H (n+1) ≃L[ℂ] H (n+1)) (m : ℤ) :
    Tautological.O b (-m) ≅ InternalHom.dual (Tautological.O b m) :=
  Tautological.sheafDual b m

example (h : A.Pure n) (p : ℕ) :
    (Tangent.forms h p).data.sectionSheaf ≅ kernel (Tangent.scalarDbar A p 0) :=
  Tangent.scalarOmegaKernel h p

example [T2Space X] [SecondCountableTopology X] (h : A.Pure n)
    (E : Object A m) (p q : ℕ) (hp : p ≤ n) (hq : q ≤ n) :
    Tangent.currents h p q E ≅ (Tangent.testFrames h p q E).currentSheaf :=
  Tangent.currentIso h p q E hp hq
