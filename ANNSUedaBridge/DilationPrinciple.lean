module

public import ANNSUedaBridge.FormalClosure

/-! # ANNS IV.6.14. The topological criterion and the Picard kernel. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false
open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Functions
open Panels ANNS.ChapterII.OrderedCech Homogeneous
open scoped Panels Functions
namespace Dilation
variable (d : Dilation C) {J : Type} {Ω : Set X}
variable {D : Panels C} {A : Cover C J Ω} (S : D.Selection A)

variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)
include hr hc

open AnalyticPicard

/-- The restriction to every finite order, viewed in the product. -/
def tests (C : Set X) : (convergent C).HOne →ₗ[ℂ] ∀ n,(jets C n).HOne :=
  LinearMap.pi (linearRestriction C)

omit hr hc [T2Space X] in
theorem tests_zero (x : (convergent C).HOne) : tests C x = 0 ↔ x ∈ Kfor C :=
  ⟨fun h n => congrFun h n,fun h => funext (fun n => h n)⟩

include d

theorem separated_iff :
    @T2Space (convergent C).HOne (Families.natural C) ↔ Kfor C = ⊥ := by
  let _ := Families.natural C
  let _ := Families.group (id : Panels C → Panels C)
  rw [IsTopologicalAddGroup.t2Space_iff_zero_closed,← closure_eq_iff_isClosed,
    ← d.proposition_3_3 hr hc]
  exact ⟨fun h => SetLike.ext' h,fun h => congrArg (fun A : AddSubgroup (convergent C).HOne => (A : Set (convergent C).HOne)) h⟩

theorem jet_injectivity :
    @T2Space (convergent C).HOne (Families.natural C) ↔ Injective (tests C) := by
  rw [d.separated_iff hr hc]
  constructor
  · intro h x y he
    apply sub_eq_zero.mp
    have hm : x-y ∈ Kfor C := (tests_zero _).mp (by rw [map_sub,he,sub_self])
    rw [h] at hm
    exact hm
  · intro h
    exact eq_bot_iff.mpr (fun x hx => h (((tests_zero x).mpr hx).trans (map_zero _).symm))

/-- IV.6.14, its topological criterion. This only requires the holomorphic
deformation and works even when the compact reduced curve is singular. -/
theorem corollary_6_14 :
    Line.FPLB C ↔ @T2Space (convergent C).HOne (Families.natural C) :=
  (Center.fplb_iff hr hc).trans (d.separated_iff hr hc).symm

theorem picard_kernel :
    let _ := Families.natural C
    let _ := Families.group (id : Panels C → Panels C)
    ∃ e : Multiplicative ↥((⊥ : AddSubgroup (convergent C).HOne).topologicalClosure) ≃*
      (rho C).ker,∀ x,(e x).val = Exp hc (Multiplicative.ofAdd x.toAdd.val) := by
  let _ := Families.natural C
  let _ := Families.group (id : Panels C → Panels C)
  have h : (⊥ : AddSubgroup (convergent C).HOne).topologicalClosure = Kfor C :=
    SetLike.ext' (d.proposition_3_3 hr hc).symm
  dsimp only
  rw [h]
  exact ⟨Center.corollary_6_12 hr hc,Center.corollary_6_12_apply hr hc⟩

end Dilation
end
end ANNS.ChapterIV.JetTopology
