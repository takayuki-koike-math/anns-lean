module

public import ANNSUedaBridge.ObstructionDegree
public import Oka.SerreSupport

/-! # ANNS IV.6.13. The reduced jet sheaf is a sheaf of functions. -/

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


open Line.InfinitesimalLayer
namespace Center
set_option Elab.async false
set_option maxHeartbeats 420000
variable {J : Type} {Ω : Set X} {U V : Opens C} {m n : ℕ}


def value (p : U) : S U 0 →+* ℂ :=
  (pointValue (E := ℂ × ℂ) C 0 p.val).comp (evaluation C 0 U p)

theorem value_near (u : S U 0) (p : U) (r : NearRepresentative u p)
    (q : U) (h : q.val.val ∈ r.domain) : r.func q.val.val = value q u :=
  congrArg (pointValue (E := ℂ × ℂ) C 0 q.val) (r.represents _ ⟨q.val.property,h⟩)

theorem value_ext {u v : S U 0} (h : ∀ p : U,value p u = value p v) : u = v := by
  apply Subtype.ext
  funext p
  obtain ⟨r⟩ := u.exists_nearRepresentative p
  obtain ⟨s⟩ := v.exists_nearRepresentative p
  have e : Ideal.Quotient.mk (ideal C p.val.val ^ (0+1))
      (Main.scalarPointGerm _ r.isOpen r.func r.holomorphic _ r.point_mem) = u.val p :=
    r.represents _ ⟨p.val.property,r.point_mem⟩
  have e' : Ideal.Quotient.mk (ideal C p.val.val ^ (0+1))
      (Main.scalarPointGerm _ s.isOpen s.func s.holomorphic _ s.point_mem) = v.val p :=
    s.represents _ ⟨p.val.property,s.point_mem⟩
  rw [← e,← e']
  apply Ideal.Quotient.eq.mpr
  rw [zero_add,pow_one]
  refine (mem_centerStalkIdeal_representative _ _ _ _ (r.func - s.func) rfl).mpr ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (r.isOpen.mem_nhds r.point_mem),mem_nhdsWithin_of_mem_nhds
    (s.isOpen.mem_nhds s.point_mem)] with x hx hr hs
  let q : U := ⟨⟨x,hx⟩,r.trace_subset x ⟨hx,hr⟩⟩
  exact sub_eq_zero.mpr ((value_near u p r q hr).trans ((h q).trans (value_near v p s q hs).symm))

end Center

end
end ANNS.ChapterIV.SmoothCurve
