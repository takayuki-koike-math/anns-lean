module

public import ANNSUedaBridge.WeightPrimitive

/-! # ANNS IV.3.3. The coefficient class of a jet boundary vanishes. -/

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

def along : Refinement (X := TopCat.of C) (d.shrink D).trace S.tr :=
  ⟨S.idx,fun i p h => (d.trace p.property).mpr (S.le i h)⟩

def vertex (n : ℕ) (b : S.Vertices) (a : S.val) : (convergent C).group (S.tr a) := by
  let g := d.part n le_rfl (b a)
  refine ⟨fun p => stalk g p.val.val ((d.trace p.val.property).mpr p.property),?_⟩
  intro p
  exact ⟨d.tube (S.window a),(d.tube (S.window a)).isOpen,
    (d.trace p.val.property).mpr p.property,lift g.val,regular _,fun _ _ => rfl⟩

theorem zero_of_solution (u : D.cycles) (h : u ∈ S.solutions n) :
    (d.shrink D).toGerm (d.component u n) = 0 := by
  obtain ⟨b,c,hc⟩ := h
  let w := (d.shrink D).analytic (d.component u n)
  change w.cohomology = 0
  rw [← w.over_class S.covers (d.along S),Cycle.zero_iff_glues]
  refine ⟨d.vertex S n b,?_⟩
  intro a r p ha hr
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  have h₁ : p.val ∈ d.tube (S.window a) := (d.trace p.property).mpr ha
  have h₂ : p.val ∈ d.tube (S.window r) := (d.trace p.property).mpr hr
  filter_upwards [(d.tube (S.window a)).isOpen.mem_nhds h₁,
    (d.tube (S.window r)).isOpen.mem_nhds h₂] with x hx hy
  have h₃ : x ∈ d.tube (D.patch (S.idx a)) := fun _ ht => S.le a (d.sweep hx ht)
  have h₄ : x ∈ d.tube (D.patch (S.idx r)) := fun _ ht => S.le r (d.sweep hy ht)
  have e := d.primitive S (n := n) u b a r (c a r) (fun y ha hr =>
    (S.residual_at u b a r y ha hr).trans (hc a r y ha hr)) hx hy
  exact (value (d.part n le_rfl (b a)) hx).trans (e.trans
    (congrArg₂ (· + ·) (value ((d.component u n).val (S.idx a) (S.idx r))
      (x := x) ⟨h₃,h₄⟩).symm (value (d.part n le_rfl (b r)) hy).symm))

end Dilation
end
end ANNS.ChapterIV.JetTopology
