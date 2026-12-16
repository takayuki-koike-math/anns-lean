module

public import ANNS.ChapterII.GeometricDescentPointwise
public import ANNS.ChapterII.GeometricDescentRecover
public import ANNS.ChapterII.GeometricDescentSmooth

/-! # ANNS II.3.103. Continuity, smoothness and holomorphicity can all be tested on matrix entries. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricDescent

open Modules Descent Descent.Frame RankDescent BundleSections
open InternalHom (space)
open Filter Topology Matrix Bundle
open scoped Manifold ContDiff Classical
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S} {r s : ℕ}

/-- Regularity is local on the underlying space. -/
def Local (B : Functions S) : Prop :=
  ∀ {f g : S → ℂ} {x : S}, B.good g x → f =ᶠ[𝓝 x] g → B.good f x

theorem continuous_local (S : TopCat.{0}) : Local (Functions.continuous S) :=
  fun h e ↦ ContinuousAt.congr_of_eventuallyEq h e

theorem smooth_local (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : TopCat.{0}) [ChartedSpace H S] : Local (smoothRing H S) :=
  fun h e ↦ ContMDiffAt.congr_of_eventuallyEq h e

theorem holomorphic_local (Ω : Opens ℂ) : Local (Functions.holomorphic Ω) :=
  fun h e ↦ MDifferentiableAt.congr_of_eventuallyEq h e

namespace Local
variable (hB : Local B)

include hB in
theorem value_good (a : B.ring U) (f : S → ℂ) (hf : ∀ x : U, f x.val = a.val x)
    {x : S} (hx : x ∈ U) : B.good f x := by
  obtain ⟨V,hv,k,l,hl⟩ := a.property ⟨x,hx⟩
  apply hB (hl ⟨x,hv⟩).1
  filter_upwards [V.isOpen.mem_nhds hv] with y hy
  exact (hf (k ⟨y,hy⟩)).trans (hl ⟨y,hy⟩).2.symm

include hB in
theorem entries_of_section (g : GLr (X := space B) r U) (f : S → ComplexGL r)
    (h : ∀ x : U, f x.val = evaluate B x g) : entries B U (fun x ↦ (f x).val) := by
  intro i j x hx
  exact hB.value_good (U := U) (g.val i j) _ (fun z ↦
    congrArg (fun m : ComplexGL r ↦ m.val i j) (h z)) hx

include hB in
theorem regular_iff (f : S → ComplexGL r) :
    RegularGL B U f ↔ entries B U (fun x ↦ (f x).val) := by
  refine ⟨And.left,fun h ↦ ⟨h,?_⟩⟩
  apply hB.entries_of_section ((ofEntries f h)⁻¹) (fun x ↦ (f x)⁻¹)
  intro x
  rw [map_inv,ofEntries_value]

include hB in
theorem regular_evaluateOn (g : GLr (X := space B) r U) : RegularGL B U (evaluateOn B g) :=
  (hB.regular_iff _).mpr (hB.entries_of_section g _ (fun x ↦ evaluateOn_mem _ x.property))

include hB in
theorem regular_cocycle (A : Cocycle (space B) r) : IsRegular (cocycle A) B :=
  fun i j ↦ hB.regular_evaluateOn (A.matrix i j)

end Local

end ANNS.ChapterII.Ringed.GeometricDescent
