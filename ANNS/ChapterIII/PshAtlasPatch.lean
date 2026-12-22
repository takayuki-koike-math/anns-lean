module

public import ANNS.ChapterIII.PshReducedSame
public import ANNS.ChapterIII.OkaManifoldAtlas
public import ANNS.ChapterIII.StrictChartSmooth

/-! # ANNS III.2.87. An arbitrary admissible chart as a presentation, and the comparison with the original atlas sheaf. -/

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

open Plurisubharmonic.Strict AnalyticGeometry.Potentials

variable {l : ℕ∞ω}

open Oka

theorem same_atlas [T2Space X] [SecondCountableTopology X] (A : Atlas X) :
    Space.SameFunctions (base (example_2_31_i A.manifold)) A.oka := by
  refine (same_reduced _ (AnalyticGeometry.Components.manifold_reduced A.manifold)).trans ⟨?_,?_⟩
  · exact fun V s ↦ ⟨s,fun z ↦ (value (A := A) (W := V) s z).symm⟩
  exact fun V s ↦ ⟨s,fun z ↦ value (A := A) (W := V) s z⟩

theorem Admits.presentation (ha : A.Admits a) :
    Stein.Presentation (Grauert.onOpen A.oka (ChartModel.source a))
      (fun p : ChartModel.source a ↦ a.e p.val) := by
  let U : Opens X := ChartModel.source a
  let u (x : U) := a.e x.val
  have he : Topology.IsOpenEmbedding u := a.e.isOpenEmbedding_restrict
  refine ⟨he.isEmbedding,?_,?_,?_⟩
  · intro x
    refine ⟨0,fun _ _ ↦ 0,fun _ ↦ analyticAt_const,?_⟩
    filter_upwards [he.isOpen_range.mem_nhds (mem_range_self x)] with z hz
    exact ⟨fun _ _ ↦ rfl,fun _ ↦ hz⟩
  · intro V g hg
    refine ⟨A.ofGood (Stein.Open.up U V) (g ∘ a.e) ?_,fun _ ↦ rfl⟩
    rintro _ ⟨x,hx,rfl⟩
    have hr : x.val ∈ a.e.source := x.property
    exact (hg x hx).comp_of_eq (good_chart ha hr)
      (congrArg a.e ((A.chart x.val).e.left_inv (A.mem _)))
  · intro x V hx b
    let W := Stein.Open.up U V
    let t : A.Ring W := b
    refine ⟨extend t ∘ a.e.symm,(good_iff ha x.property).mp
      (extend_good t ((Stein.Open.up_mem U x).mpr hx)),Eventually.of_forall fun y hy ↦ ?_⟩
    change _ = extend t (a.e.symm (a.e y.val))
    rw [a.e.left_inv (show y.val ∈ a.e.source from y.property)]
    exact (extend_eq t ⟨y.val,(Stein.Open.up_mem U y).mpr hy⟩).symm

def Admits.patch (ha : A.Admits a) (hx : x ∈ a.e.source) : Space.Patch A.oka x :=
  ⟨ChartModel.source a,hx,a.dim,a.e,ha.presentation⟩

theorem Admits.germ {E : Type} (ha : A.Admits a) (hx : x ∈ a.e.source)
    {P : Space.Condition E} {g : X → E} (h : Space.InPatch (ha.patch hx) P g) :
    ∃ S : Set (H a.dim), IsOpen S ∧ a.e x ∈ S ∧
      ∃ w : H a.dim → E,P a.dim S w ∧ g ∘ a.e.symm =ᶠ[𝓝 (a.e x)] w := by
  obtain ⟨S,w,ho,hy,hw,he⟩ := h
  refine ⟨S,ho,hy,w,hw,?_⟩
  filter_upwards [(a.e.tendsto_symm hx).eventually he,
    a.e.open_target.mem_nhds (a.e.map_source hx)] with z hz hz'
  exact hz.trans (congrArg w (a.e.right_inv hz'))

theorem Admits.germ_back {E : Type} (ha : A.Admits a) (hx : x ∈ a.e.source)
    {P : Space.Condition E} {g : X → E} {S : Set (H a.dim)}
    (ho : IsOpen S) (hy : a.e x ∈ S) (hg : P a.dim S (g ∘ a.e.symm)) :
    Space.Extends A.oka P g x :=
  ⟨ha.patch hx,S,g ∘ a.e.symm,ho,hy,hg,
    (a.e.eventually_left_inverse hx).mono fun _ he ↦ congrArg g he.symm⟩

end Atlas

end ANNS.ChapterIII.ComplexGeometry
