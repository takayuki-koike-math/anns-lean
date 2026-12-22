module

public import ANNS.ChapterIII.CurveTorusIdentification

/-! # ANNS III.2, p. 515. Descent of a regular quotient with holomorphic local sections. -/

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

open Atlas Bundle HolBundle Matrix
open scoped Bundle CousinData.Vector

namespace TranslationCurve

open HolBundle.Presentation


open Function
open Metric
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {p : ℂ → X} {z w : ℂ} {A : Atlas X}

open ANNS ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Elliptic

namespace PlaneCover

variable {q : ℂ → Y} {B : Atlas Y} {u v : ℂ}

variable (hp : IsCoveringMap p) (ha : Lift.LocalBiholo A hp.isLocalHomeomorph line)
    [ConnectedSpace X]

include ha in
theorem descend (hq : line.Regular B q)
    (hs : ∀ y, ∃ s : Y → ℂ,B.RegularAt line s y ∧ q ∘ s =ᶠ[𝓝 y] id)
    (he : ∀ z w,p z = p w ↔ q z = q w) :
    ∃ E : A.Biholo B,∀ z,E.e (p z) = q z := by
  have h := periodic_of_plane hp ha
  obtain ⟨a,ha'⟩ := h.quotient.surjective.hasRightInverse
  let g := q ∘ a
  have hg (z : ℂ) : g (p z) = q z := (he _ _).mp (ha' _)
  have hb : Bijective g := by
    constructor
    · intro x y hxy
      exact ((ha' _).symm.trans ((he _ _).mpr hxy)).trans (ha' _)
    intro y
    obtain ⟨s,_,he'⟩ := hs y
    exact ⟨p (s y),(hg _).trans he'.eq_of_nhds⟩
  let e := Equiv.ofBijective g hb
  refine ⟨⟨e,?_,?_⟩,hg⟩
  · intro x
    obtain ⟨z,rfl⟩ := h.quotient.surjective x
    let d := hp.isLocalHomeomorph
    let l := d.localInverseAt z
    apply ((hq (l (p z))).comp (ha.2 z)).congr
    filter_upwards [l.open_source.mem_nhds d.apply_self_mem_localInverseAt_source] with y hy
    exact (hg (l y)).symm.trans (congrArg g (d.apply_localInverseAt_of_mem hy))
  intro y
  obtain ⟨s,hs,he⟩ := hs y
  apply ((ha.1 _).comp hs).congr
  filter_upwards [he] with t ht
  exact e.injective ((hg (s t)).trans (ht.trans (e.apply_symm_apply t).symm))

include ha in
theorem zero (h0 : ∀ w,p w = p 0 → w = 0) :
    ∃ E : A.Biholo line,∀ z,E.e (p z) = z := by
  apply descend hp ha (identity line) (fun y => ⟨id,identity line y,EventuallyEq.rfl⟩)
  intro z w
  constructor
  · intro he
    exact (sub_eq_zero.mp (h0 (w-z) ((periodic_of_plane hp ha).fiber.mp he))).symm
  exact congrArg p

end PlaneCover

end TranslationCurve

end ANNS.ChapterIII.ComplexGeometry
