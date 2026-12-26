module

public import ANNSUedaBridge.Ueda81Bundle

/-! # ANNS IV.8.1. Local freeness of the source and the action of ambient functions. -/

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
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
variable {J K I : Type} {Ω Ψ : Set X} {m n : ℕ}
    {A : System C J Ω} {B : System C K Ψ} {ι : K → J}

namespace System

namespace FlatData

open CategoryTheory.Limits Opposite
variable {U V W : Opens C} (D : FlatData C J)

def scaleAt (p : C) (a : Stalk p.val) (s : D.Fiber p) : D.Fiber p :=
  ⟨fun i => a * s.val i,by
    intro i j hi hj
    exact (congrArg (a * ·) (s.property i j hi hj)).trans (mul_assoc _ _ _).symm⟩

def scale (a : ambient V) (s : D.extension.group V) : D.extension.group V :=
  ⟨fun p => D.scaleAt p.val (a.val p) (s.val p),fun U h i hi =>
    (show ((restrictScalar h a).val * (fun p : U => (s.val ⟨p.val,h p.property⟩).val
      ⟨i,hi p.property⟩)) ∈ ambient U from
        (ambient U).mul_mem (restrictScalar h a).property (s.property U h i hi))⟩

def component (s : D.extension.group V) (i : J) (h : V ≤ D.line.patches C i) :
    ambient V :=
  ⟨fun p => (s.val p).val ⟨i,h p.property⟩,s.property V le_rfl i h⟩

def localFrame (i : J) (h : V ≤ D.line.patches C i) : D.extension.group V :=
  D.extension.resHom (homOfLE h) (D.frame i)

theorem expansion (s : D.extension.group V) (i : J) (h : V ≤ D.line.patches C i) :
    D.scale (D.component s i h) (D.localFrame i h) = s := by
  apply Subtype.ext
  funext p
  apply Subtype.ext
  funext j
  exact ((s.val p).property i j.val (h p.property) j.property).symm

theorem component_scale (a : ambient V) (s : D.extension.group V)
    (i : J) (h : V ≤ D.line.patches C i) :
    D.component (D.scale a s) i h = a * D.component s i h := rfl

theorem component_frame (i : J) (h : V ≤ D.line.patches C i) :
    D.component (D.localFrame i h) i h = 1 := by
  apply Subtype.ext
  funext p
  exact D.frame_self i p.val (h p.property)

def trivialization (i : J) (h : V ≤ D.line.patches C i) :
    D.extension.group V ≃+ ambient V where
  toFun s := D.component s i h
  invFun a := D.scale a (D.localFrame i h)
  left_inv s := D.expansion s i h
  right_inv a := by
    change D.component (D.scale a _) i h = _
    rw [component_scale,component_frame,mul_one]
  map_add' _ _ := rfl

theorem frame_change (i j : J) (hi : V ≤ D.line.patches C i)
    (hj : V ≤ D.line.patches C j) :
    D.localFrame i hi = D.scale (D.transitionGerm i j hi hj) (D.localFrame j hj) :=
  (D.expansion (D.localFrame i hi) j hj).symm

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
