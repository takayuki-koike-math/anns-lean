module

public import ANNS.ChapterIII.GrauertConvexity
public import ANNS.ChapterIII.PshAtlasJoint

/-! # ANNS III.2.179. Holomorphic Runge approximation from arbitrary levels of a strict exhaustion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.CurveRunge


open ComplexGeometry ComplexTangent TopologicalSpace Atlas
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart Y}
    {U : Opens X} {K : Set X} {f : X → ℂ} {ε : ℝ}

open CategoryTheory ANNS.ChapterII ANNS.ChapterII.Ringed
open AnalyticGeometry AnalyticGeometry.Exhaustion
open Plurisubharmonic Plurisubharmonic.Strict
open scoped Manifold ContDiff
variable [T2Space X] [SecondCountableTopology X]
    {φ : X → ℝ} {c : ℝ}

abbrev functions (A : Atlas X) :=
  ReducedFunctions.functions (example_2_31_i A.manifold) (Components.manifold_reduced A.manifold)

theorem hol_iff :
    Oka.Grauert.Convexity.Hol (functions A) U f ↔ ∀ x ∈ U,A.Good f x := by
  constructor
  · rintro ⟨s,h⟩ x hx
    exact section_good (A:=A) (W:=U) s (fun y => (Atlas.value _ _).symm.trans (h y)) hx
  intro h
  exact ⟨ofGood A U f h,fun x => Atlas.value _ x⟩

theorem on_level (d : A.RealCOn ∞ φ univ) (s : A.StrictPshOn (Plane.ofReal φ) univ)
    (e : Exhausts φ) (hf : ∀ x, φ x < c → A.Good f x)
    (hk : IsCompact K) (hi : ∀ x ∈ K,φ x < c) (he : 0 < ε) :
    ∃ w : X → ℂ,(∀ x,A.Good w x) ∧ ∀ x ∈ K,‖w x - f x‖ ≤ ε := by
  have dk : A.RealCOn 2 φ univ := by
    intro x _
    apply (Atlas.realC_iff (A.admits_chart x) (A.mem x)).mpr
    exact ((Atlas.realC_iff (A.admits_chart x) (A.mem x)).mp (d x trivial)).of_le (by simp)
  let h := example_2_31_i A.manifold
  have tt : Bump.Tail h φ c := ⟨continuous_iff_continuousAt.mpr
    (fun x => (d x trivial).continuousAt),e,fun x _ =>
      (Atlas.space_Ck_strict (A:=A) isOpen_univ).mpr ⟨dk,s⟩ x trivial⟩
  have ht := Bump.Tail.approximate_reduced h A.manifold tt le_rfl
  obtain ⟨w,hw,ha,_⟩ := ht.near (hol_iff.mpr hf) hk (fun _ hx => hi _ hx)
    finite_empty (empty_subset _) (disjoint_empty _) 0 he
  exact ⟨w,fun x => hol_iff.mp hw x trivial,ha⟩

end ANNS.ChapterIII.CurveRunge
