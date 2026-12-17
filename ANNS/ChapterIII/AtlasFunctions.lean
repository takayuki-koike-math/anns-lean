module

public import ANNS.ChapterIII.HolomorphicAtlas

/-! # ANNS III.2.1–2. Holomorphic functions in any compatible coordinates -/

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u v : X → E} {w : Y → E}

def InChart (a : Chart X) (u : X → E) (x : X) : Prop :=
  AnalyticAt ℂ (u ∘ a.e.symm) (a.e x)

def Good (A : Atlas X) (u : X → E) (x : X) : Prop :=
  InChart (A.chart x) u x

theorem InChart.comp {a : Chart X} {b : Chart Y} (hw : InChart b w (F x))
    (hf : Chart.RegularAt a b F x) (ha : x ∈ a.e.source) (hb : F x ∈ b.e.source) :
    InChart a (w ∘ F) x := by
  have hg : AnalyticAt ℂ (w ∘ b.e.symm) (Chart.coord a b F (a.e x)) := by
    rw [Chart.coord_at ha]
    exact hw
  apply (hg.comp hf.2).congr
  filter_upwards [(a.e.tendsto_symm ha).eventually
    (hf.1.eventually (b.e.eventually_left_inverse hb))] with z hz
  exact congrArg w hz

theorem Good.comp (hw : B.Good w (F x)) (hf : A.RegularAt B F x) : A.Good (w ∘ F) x :=
  InChart.comp hw hf (A.mem x) (B.mem _)

theorem good_iff {a : Chart X} (ha : A.Admits a) (hx : x ∈ a.e.source) :
    A.Good u x ↔ InChart a u x :=
  ⟨fun h ↦ InChart.comp h (ha x hx).2 hx (A.mem _),
   fun h ↦ InChart.comp h (ha x hx).1 (A.mem _) hx⟩

theorem Good.congr (h : A.Good u x) (he : u =ᶠ[𝓝 x] v) : A.Good v x :=
  AnalyticAt.congr h (he.comp_tendsto ((A.chart x).e.tendsto_symm (A.mem x)))

theorem Good.continuousAt (h : A.Good u x) : ContinuousAt u x := by
  have hs : AnalyticAt ℂ (u ∘ (A.chart x).e.symm) ((A.chart x).e x) := h
  apply (hs.continuousAt.comp ((A.chart x).e.continuousAt (A.mem x))).congr_of_eventuallyEq
  filter_upwards [(A.chart x).e.eventually_left_inverse (A.mem x)] with y hy
  exact congrArg u hy.symm

theorem Good.near [CompleteSpace E] (h : A.Good u x) : ∀ᶠ y in 𝓝 x, A.Good u y := by
  have hs : AnalyticAt ℂ (u ∘ (A.chart x).e.symm) ((A.chart x).e x) := h
  filter_upwards [(A.chart x).e.open_source.mem_nhds (A.mem x),
    ((A.chart x).e.continuousAt (A.mem x)).eventually hs.eventually_analyticAt] with y hy hh
  exact (good_iff (A.admits_chart x) hy).mpr hh

theorem good_pi {D : X → H n} :
    A.Good D x ↔ ∀ i, A.Good (fun z ↦ D z i) x :=
  analyticAt_pi_iff (f := fun i z ↦ D ((A.chart x).e.symm z) i)

theorem good_chart {a : Chart X} (ha : A.Admits a) (hx : x ∈ a.e.source) :
    A.Good a.e x := (ha x hx).1.2

theorem regularAt_iff {b : Chart Y} (hb : B.Admits b) (hy : F x ∈ b.e.source) :
    A.RegularAt B F x ↔ ContinuousAt F x ∧ ∀ i, A.Good (fun z ↦ b.e (F z) i) x := by
  rw [coordinates (A.admits_chart x) hb (A.mem x) hy]
  exact and_congr_right fun _ ↦ (good_pi (D := b.e ∘ F))

end Atlas

end ANNS.ChapterIII.ComplexGeometry
