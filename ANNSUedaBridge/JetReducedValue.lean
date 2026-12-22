module

public import ANNSUedaBridge.JetFrameLifting

/-! # ANNS IV.6.7. Every reduced global function is locally constant, including on singular curves. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

namespace Line.GlobalJet
variable {m n k : ℕ} {J : Type} {Ω : Set X}

open scoped Classical
def reducedValue (u : Space C 0) (x : X) : ℂ :=
  if h : x ∈ C then pointValue C 0 ⟨x,h⟩ (ev ⟨x,h⟩ 0 u) else 0

theorem reduced_at (u : Space C 0) (p : C) :
    reducedValue u p.val = pointValue C 0 p (ev p 0 u) :=
  dite_eq_left p.property

theorem near_value (u : Space C 0) (p : C) (r : NearRepresentative u ⟨p,trivial⟩)
    (x : X) (h : x ∈ C ∩ r.domain) : r.func x = reducedValue u x := by
  let q : C := ⟨x,h.1⟩
  have e : Ideal.Quotient.mk (ideal C x ^ (0+1))
      (Main.scalarPointGerm r.domain r.isOpen r.func r.holomorphic x h.2) =
        ev q 0 u := r.represents x h
  rw [reduced_at u q,← e]
  rfl

variable [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C)
include hr hc

theorem reduced_constant (u : Space C 0) (p : C) :
    ∀ᶠ x in 𝓝[C] p.val, reducedValue u x = reducedValue u p.val := by
  have he := Normalization.compactReducedNormRigidity_proved C hr hc Unit
    (fun _ => univ) (fun _ => isOpen_univ) (fun _ _ => mem_iUnion.mpr ⟨(),trivial⟩) (fun _ => reducedValue u)
    (by
      intro _ x hx
      let q : C := ⟨x,hx.1⟩
      obtain ⟨r⟩ := u.exists_nearRepresentative ⟨q,trivial⟩
      exact ⟨r.domain,r.isOpen,r.point_mem,r.func,r.holomorphic,
        fun y h => near_value u q r y ⟨h.1.1,h.2⟩⟩)
    (fun _ _ _ _ _ => rfl) ()
  obtain ⟨W,ho,hW⟩ := isOpen_induced_iff.mp (he.isOpen_fiber (reducedValue u p.val))
  have hp : p.val ∈ W := by
    change (⟨p.val,p.property,trivial⟩ : ↥(C ∩ univ)) ∈ (Subtype.val : ↥(C ∩ univ) → X) ⁻¹' W
    rw [hW]
    rfl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hp)]
    with x hx hx'
  have hxw : (⟨x,hx,trivial⟩ : ↥(C ∩ univ)) ∈ (Subtype.val : ↥(C ∩ univ) → X) ⁻¹' W := hx'
  rw [hW] at hxw
  exact hxw

theorem reduced_germ (u : Space C 0) (p : C) :
    ev p 0 u = Ideal.Quotient.mk _ (scalar p.val (reducedValue u p.val)) := by
  obtain ⟨r⟩ := u.exists_nearRepresentative ⟨p,trivial⟩
  have e : Ideal.Quotient.mk (ideal C p.val ^ (0+1))
      (Main.scalarPointGerm _ r.isOpen r.func r.holomorphic _ r.point_mem) = ev p 0 u :=
    r.represents _ ⟨p.property,r.point_mem⟩
  rw [← e]
  apply Ideal.Quotient.eq.mpr
  rw [zero_add,pow_one]
  refine (mem_centerStalkIdeal_representative _ _ _ _
    (fun x => r.func x - reducedValue u p.val) rfl).mpr ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (r.isOpen.mem_nhds r.point_mem),reduced_constant hr hc u p] with x hx hx' hk
  exact sub_eq_zero.mpr ((near_value u p r x ⟨hx,hx'⟩).trans hk)

end Line.GlobalJet

end
end ANNS.ChapterIV.SmoothCurve
