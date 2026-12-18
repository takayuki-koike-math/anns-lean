module

public import ANNS.ChapterIII.StrictAtlas
public import ANNS.ChapterIII.PluriharmonicSmooth

/-! # ANNS III.2.85. Real differentiability on a varying-dimensional atlas and the intrinsic strict Hessian test. -/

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

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

open Plurisubharmonic Metric

variable {u w : X → WithBot ℝ} {v : Y → WithBot ℝ} {d : Chart X} {r : X → ℝ}

open Plurisubharmonic.Strict

open scoped ComplexOrder

variable {l : ℕ∞ω}

def RealCIn (a : Chart X) (l : WithTop ℕ∞) (r : X → ℝ) (x : X) : Prop :=
  ContDiffAt ℝ l (r ∘ a.e.symm) (a.e x)

def RealCAt (A : Atlas X) (l : WithTop ℕ∞) (r : X → ℝ) (x : X) : Prop :=
  RealCIn (A.chart x) l r x

def RealCOn (A : Atlas X) (l : WithTop ℕ∞) (r : X → ℝ) (U : Set X) : Prop :=
  ∀ x ∈ U, A.RealCAt l r x

theorem RealCIn.change (h : RealCIn d l r x) (hf : Chart.RegularAt a d id x)
    (ha : x ∈ a.e.source) (hd : x ∈ d.e.source) : RealCIn a l r x := by
  have hh : ContDiffAt ℝ l (r ∘ d.e.symm) (Chart.coord a d id (a.e x)) := by
    rw [Chart.coord_at ha]
    exact h
  apply (hh.comp (a.e x) (hf.2.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
  filter_upwards [(a.e.tendsto_symm ha).eventually (d.e.eventually_left_inverse hd)] with z hz
  exact congrArg r hz.symm

theorem realC_iff (ha : A.Admits a) (hx : x ∈ a.e.source) :
    A.RealCAt l r x ↔ RealCIn a l r x :=
  ⟨fun h ↦ RealCIn.change h (ha x hx).2 hx (A.mem x),fun h ↦ h.change (ha x hx).1 (A.mem x) hx⟩

theorem RealCAt.continuousAt (hr : A.RealCAt l r x) : ContinuousAt r x := by
  let a := A.chart x
  have h : ContDiffAt ℝ l (r ∘ a.e.symm) (a.e x) := hr
  apply (h.continuousAt.comp (a.e.continuousAt (A.mem x))).congr
  filter_upwards [a.e.eventually_left_inverse (A.mem x)] with y hy
  exact congrArg r hy

theorem RealCOn.chart (hr : A.RealCOn l r U) (ha : A.Admits a) :
    ContDiffOn ℝ l (r ∘ a.e.symm) (coordsOn a U) := by
  intro z hz
  have h := (realC_iff ha (a.e.map_target hz.1)).mp (hr _ hz.2)
  unfold RealCIn at h
  rw [a.e.right_inv hz.1] at h
  exact h.contDiffWithinAt

theorem Pure.realCAt_iff (h : A.Pure n) :
    letI := h.charted
    A.RealCAt l r x ↔ ContMDiffAt 𝓘(ℝ,H n) 𝓘(ℝ,ℝ) l r x := by
  let := h.charted
  rw [_root_.contMDiffAt_iff,modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ]
  exact ⟨fun hr ↦ ⟨hr.continuousAt,(realC_iff (h.admitted x) (h.mem x)).mp hr⟩,
    fun hr ↦ (realC_iff (h.admitted x) (h.mem x)).mpr hr.2⟩

theorem Pure.realCOn_iff (h : A.Pure n) :
    letI := h.charted
    A.RealCOn l r univ ↔ ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ,ℝ) l r := by
  let := h.charted
  exact ⟨fun hr y ↦ (h.realCAt_iff).mp (hr y trivial),fun hr y _ ↦ (h.realCAt_iff).mpr (hr y)⟩

theorem strict_hessian_at (ha : A.Admits a) (hx : x ∈ a.e.source) (hr : A.RealCAt 2 r x) :
    A.StrictPshAt (Plane.ofReal r) x ↔ (matrix (r ∘ a.e.symm) (a.e x)).PosDef :=
  (strict_chart_iff ha hx).trans (strict_iff_at ((realC_iff ha hx).mp hr))

theorem strict_hessian (hr : A.RealCOn 2 r U) :
    A.StrictPshOn (Plane.ofReal r) U ↔ ∀ a : Chart X,A.Admits a →
      ∀ z ∈ coordsOn a U,(matrix (r ∘ a.e.symm) z).PosDef := by
  constructor
  · intro h b hb w hw
    have hp := (strict_hessian_at hb (b.e.map_target hw.1) (hr _ hw.2)).mp (h _ hw.2)
    rwa [b.e.right_inv hw.1] at hp
  exact fun h z hz ↦ (strict_hessian_at (A.admits_chart z) (A.mem z) (hr z hz)).mpr
    (h _ (A.admits_chart z) _ (mem_coords (A.mem z) hz))

end Atlas

end ANNS.ChapterIII.ComplexGeometry
