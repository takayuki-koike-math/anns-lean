module

public import ANNS.ChapterIII.EllipticDegreeZero
public import ANNS.ChapterIII.PullbackChart

/-! # ANNS v1.2 p.517, III.2.178. Translation charts on a curve biholomorphic to a torus -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open Set Filter
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.ComplexGeometry.EllipticDifferential

open TopologicalSpace Atlas HolBundle HolBundle.Presentation
open ComplexTangent Tangent Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped ContDiff ComplexOrder

open CanonicalCoordinates KodairaEmbedding
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X} {B : Atlas Y}
    (b : A.Pure 1)


def through (e : A.Biholo B) (c : OpenPartialHomeomorph Y (H 1)) :
    OpenPartialHomeomorph X (H 1) :=
  e.toHomeomorph.toOpenPartialHomeomorph.trans c

theorem through_admits (e : A.Biholo B) {c : OpenPartialHomeomorph Y (H 1)}
    (hc : B.Admits ⟨1,c⟩) : A.Admits ⟨1,through e c⟩ :=
  pull_chart e.toHomeomorph.toOpenPartialHomeomorph (fun y _ ↦ e.hol y)
    (fun z _ ↦ e.inv z) hc

theorem through_source (e : A.Biholo B) (c : OpenPartialHomeomorph Y (H 1)) (x : X) :
    x ∈ (through e c).source ↔ e.e x ∈ c.source :=
  ⟨fun h ↦ h.2,fun h ↦ ⟨mem_univ _,h⟩⟩

theorem through_change (e : A.Biholo B) (c d : OpenPartialHomeomorph Y (H 1)) :
    through e d ∘ (through e c).symm = d ∘ c.symm := by
  funext z
  exact congrArg d (e.e.apply_symm_apply (c.symm z))

theorem through_jac (e : A.Biholo B) (c d : OpenPartialHomeomorph Y (H 1)) (x : X) :
    jac (through e c) (through e d) x = jac c d (e.e x) := by
  rw [jac,jac,through_change]
  rfl

open FiberExpansion.Elliptic

variable (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]

variable (e : A.Biholo (FiberExpansion.Elliptic.model Λ))

def torusChart (i : X) := through e (coord Λ (e.e i))

theorem admits (i : X) : A.Admits ⟨1,torusChart Λ e i⟩ :=
  through_admits e ((curveDim Λ).admitted (e.e i))

theorem mem (i : X) : i ∈ (torusChart Λ e i).source :=
  (through_source e _ i).mpr ((curveDim Λ).mem _)

theorem torus_translations (i j x : X) (hi : x ∈ (torusChart Λ e i).source)
    (hj : x ∈ (torusChart Λ e j).source) :
    ∃ z, torusChart Λ e j ∘ (torusChart Λ e i).symm =ᶠ[𝓝 (torusChart Λ e i x)] fun w ↦ w + z := by
  unfold torusChart
  rw [through_change]
  exact translations Λ (e.e i) (e.e j) (e.e x) hi.2 hj.2

def onCurve : (canonical b).data.Frame ⊤ :=
  globalFrame b (torusChart Λ e) (admits Λ e) (mem Λ e) (torus_translations Λ e)

def onCurveForm : Global (canonical b) := ⟨_,(onCurve b Λ e).sections 0⟩

theorem onCurve_nonzero (x : X) :
    ev (canonical b) x (onCurveForm b Λ e) ≠ 0 :=
  nonzero b (torusChart Λ e) (admits Λ e) (mem Λ e) (torus_translations Λ e) x

end ANNS.ChapterIII.ComplexGeometry.EllipticDifferential
