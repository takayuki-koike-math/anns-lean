module

public import ANNS.ChapterIII.DolbeaultCoefficientChart

/-! # ANNS III.2.115. Gluing characterizes the range of the global coefficient map -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}


open ANNS.SmoothFunctions
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

namespace FormTopology
open Positivity Set.powersetCard Topology

namespace Cover
variable (C : Cover P) (p q : ℕ)

def record : P.Form ⊤ p q →ₗ[ℂ] C.Family p q :=
  LinearMap.pi fun j ↦ restrictTo (C.chart j) p q

def chartForm (f : C.Family p q) (j : C.I) : P.Form (C.chart j).base p q :=
  (frameCoeffs _ p q).symm (f j)

theorem chartForm_record (v : P.Form ⊤ p q) (j : C.I) :
    C.chartForm p q (C.record p q v) j = P.restrictForm p q le_top v :=
  reconstruct (C.chart j) p q v

theorem record_point (v : P.Form ⊤ p q) {j : C.I} (hj : x ∈ (C.chart j).base)
    (a : P.Display) (ha : x ∈ a.base) (i : Fin r) :
    Form.point (C.chartForm p q (C.record p q v) j) a x i = Form.point v a x i := by
  rw [chartForm_record,Form.point_restrict _ _ _ ha hj]

theorem record_injective : Function.Injective (C.record p q) := by
  intro v w hv
  apply Form.point_ext
  intro a x ha _ i
  obtain ⟨j,hj⟩ := C.covers x
  rw [← C.record_point p q v hj a ha i,hv,C.record_point p q w hj a ha i]

def Matches (f : C.Family p q) : Prop :=
  ∀ j k (x : X), x ∈ (C.chart j).base → x ∈ (C.chart k).base →
    ∀ a : P.Display, x ∈ a.base → ∀ i, Form.point (C.chartForm p q f j) a x i =
      Form.point (C.chartForm p q f k) a x i

theorem range_iff (f : C.Family p q) :
    f ∈ LinearMap.range (C.record p q) ↔ C.Matches p q f := by
  constructor
  · rintro ⟨v,rfl⟩ j k x hj hk a ha i
    rw [record_point _ _ _ _ hj _ ha,record_point _ _ _ _ hk _ ha]
  · intro h
    have he : Form.Agrees (fun j ↦ (C.chart j).base) (C.chartForm p q f) := by
      intro j k
      apply Form.point_ext
      intro a x ha hx i
      rw [Form.point_restrict _ _ _ ha hx,Form.point_restrict _ _ _ ha hx]
      exact h j k x hx.1 hx.2 a ha i
    obtain ⟨s,hs,_⟩ := Form.glue _ _ he
    refine ⟨P.restrictForm p q C.cover_top.ge s,?_⟩
    funext j
    apply (frameCoeffs (C.chart j) p q).symm.injective
    rw [show (frameCoeffs (C.chart j) p q).symm _ =
      C.chartForm p q (C.record p q (P.restrictForm p q C.cover_top.ge s)) j from rfl,
      chartForm_record]
    exact hs j

end Cover

end FormTopology

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
