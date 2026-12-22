module

public import ANNSUedaBridge.FormalPullEquiv

/-! # ANNS IV.7.4. Testing pullbacks on a generator over a fixed retraction. -/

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
  {C : Set X} 

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (ℂ × ℂ) Y]
  {D : Set Y}
namespace Infinitesimal
variable {x : C} {y : D} {m n : ℕ}
namespace PointMap
variable (F : PointMap x y)

theorem retraction (r : PointMap y y)
    (hr : ∀ᶠ p in 𝓝 y.val, p ∈ D → r.f p = p) (s : Stalk y.val) :
    s - r.pull s ∈ ideal D y.val := by
  obtain ⟨g,hg,_⟩ := s.property
  apply (mem_centerStalkIdeal_representative _ _ _ _ (fun z => g z - g (r.f z)) ?_).mpr
  · rw [nhdsWithin,eventually_inf_principal]
    filter_upwards [hr] with p hp
    intro h
    rw [hp h,sub_self]
  change _ = s.val - (r.pull s).val
  rw [← r.of_representative hg,← hg]
  rfl

theorem base_eq (G : PointMap x y) (r : PointMap y y)
    (he : r.f ∘ F.f =ᶠ[𝓝 x.val] r.f ∘ G.f) (s : Stalk y.val) :
    F.pull (r.pull s) = G.pull (r.pull s) := by
  obtain ⟨g,hg,_⟩ := s.property
  apply Subtype.ext
  rw [← F.of_representative (r.of_representative hg),
    ← G.of_representative (r.of_representative hg)]
  apply Filter.Germ.coe_eq.mpr
  rw [nhdsSet_singleton]
  filter_upwards [he] with p hp
  exact congrArg g hp

/-- With a fixed projection, a single defining function determines the pullback
of every germ modulo a prescribed power of the ideal. -/
theorem compare (G : PointMap x y) (r : PointMap y y)
    (hr : ∀ᶠ p in 𝓝 y.val, p ∈ D → r.f p = p)
    (he : r.f ∘ F.f =ᶠ[𝓝 x.val] r.f ∘ G.f)
    (t : Stalk y.val) (ht : Ideal.span {t} = ideal D y.val)
    (hg : F.pull t - G.pull t ∈ ideal C x.val ^ n) (s : Stalk y.val) :
    F.pull s - G.pull s ∈ ideal C x.val ^ n := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    have hs := retraction r hr s
    rw [← ht] at hs
    obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hs
    have h : F.pull s - G.pull s =
        (F.pull t - G.pull t) * F.pull u + G.pull t * (F.pull u - G.pull u) := by
      have ha := congrArg F.pull hu
      have hb := congrArg G.pull hu
      rw [map_sub,map_mul,F.base_eq G r he] at ha
      rw [map_sub,map_mul] at hb
      linear_combination ha - hb
    rw [h]
    refine (ideal C x.val ^ (n+1)).add_mem (Ideal.mul_mem_right _ _ hg) ?_
    rw [pow_succ']
    have hd : t ∈ ideal D y.val := by rw [← ht]; exact Ideal.subset_span (mem_singleton t)
    have hk := Ideal.map_le_iff_le_comap.mp G.on_ideal hd
    exact Ideal.mul_mem_mul hk (ih (Ideal.pow_le_pow_right (Nat.le_succ _) hg) u)

end PointMap

end Infinitesimal
end
end ANNS.ChapterIV.SmoothCurve
