module

public import ANNSUedaBridge.OrderIso
public import ANNSUedaBridge.GermTransport

/-! # ANNS IV.8.3. Cohomology of the conormal power and evaluation of the inverse comparison. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
namespace System
variable {J : Type} {Ω : Set X} {m n : ℕ} (A : System C J Ω)
namespace Power

open ANNS.ChapterII OrderedCech OrderedCech.Comparison
variable [T2Space X] (h : interior C = ∅) (ha : A.Order 1)

def comparison (h : interior C = ∅) (ha : A.Order 1) (n : ℕ) :
    (conormalPower A n).HOne ≃+ (degree C n).HOne :=
  Coeff.cohomologyIso (sheafIso A h ha n)

variable {I : Type} {V : I → Opens C}

def divide (h : interior C = ∅) (ha : A.Order 1) (c : Cycle (degree C n) V) :
    Cycle (conormalPower A n) V := c.push (sheafIso A h ha n).inv

theorem divide_class (c : Cycle (degree C n) V) :
    (divide A h ha c).cohomology = (comparison A h ha n).symm c.cohomology :=
  c.push_class _

theorem divide_value (c : Cycle (degree C n) V) (i j : I) (p : C)
    (hi : p ∈ V i) (hj : p ∈ V j) (k : J) (hk : p ∈ A.W k) :
    mult A p k hk n ((divide A h ha c).val i j p hi hj ⟨k,hk⟩) = c.val i j p hi hj := by
  let y := divide A h ha c
  have ht : Matches A n p (y.val i j p hi hj) := (y.regular i j).1 ⟨p,hi,hj⟩
  rw [← toLayer_at A h ha p _ ht k hk]
  have e : cm V (sheafIso A h ha n).hom 1 y.edges = c.edges :=
    c.cancel_push (sheafIso A h ha n).symm
  have hp : p ∈ meet (X := TopCat.of C) V ![i,j] := by
    intro a
    fin_cases a
    · exact hi
    · exact hj
  exact congrArg (fun a : OrderedCech.Comparison.A (degree C n).sheaf V 1 =>
    (a ![i,j]).val ⟨p,hp⟩) e

end Power
end System

end
end ANNS.ChapterIV.SmoothCurve
