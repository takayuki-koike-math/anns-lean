module

public import ANNSUedaBridge.FormalLineFamily

/-! # ANNS IV.7.4. Pullback of holomorphic stalks and of the actual infinitesimal quotients. -/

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

/-- Local holomorphic map of pairs, represented only near the specified point. -/
structure PointMap (x : C) (y : D) where
  f : X → Y
  fixed : f x.val = y.val
  hol : ∀ᶠ p in 𝓝 x.val, ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ f p
  center : ∀ᶠ p in 𝓝 x.val, p ∈ C → f p ∈ D

namespace PointMap
variable (F : PointMap x y)

theorem tends : Tendsto F.f (𝓝 x.val) (𝓝 y.val) :=
  by simpa only [F.fixed] using F.hol.self_of_nhds.continuousAt.tendsto

def onFunctions :
    Filter.Germ (𝓝ˢ ({y.val} : Set Y)) ℂ →+* Filter.Germ (𝓝ˢ ({x.val} : Set X)) ℂ where
  toFun := Filter.Germ.map' (fun f => f ∘ F.f) (fun _ _ h =>
    h.comp_tendsto (by simpa only [nhdsSet_singleton] using F.tends))
  map_zero' := rfl
  map_one' := rfl
  map_add' f g := Filter.Germ.inductionOn₂ f g (fun _ _ => rfl)
  map_mul' f g := Filter.Germ.inductionOn₂ f g (fun _ _ => rfl)

def pull : Stalk y.val →+* Stalk x.val where
  toFun s := ⟨F.onFunctions s.val,by
    obtain ⟨g,hg,ha⟩ := s.property
    refine ⟨g ∘ F.f,?_,?_⟩
    · rw [← hg]
      rfl
    rw [nhdsSet_singleton] at ha ⊢
    filter_upwards [F.hol,F.tends.eventually ha] with p hp ht
    exact ht.comp p hp⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' s t := Subtype.ext (map_add F.onFunctions s.val t.val)
  map_mul' s t := Subtype.ext (map_mul F.onFunctions s.val t.val)

theorem on_ideal : Ideal.map F.pull (ideal D y.val) ≤ ideal C x.val := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro s hs
  obtain ⟨g,hg,_⟩ := s.property
  have hv : ∀ᶠ q in 𝓝 y.val, q ∈ D → g q = 0 := by
    simpa only [nhdsWithin,eventually_inf_principal] using
      (mem_centerStalkIdeal_representative 𝓘(ℂ,ℂ × ℂ) D y.val s g hg).mp hs
  change F.pull s ∈ ideal C x.val
  refine (mem_centerStalkIdeal_representative 𝓘(ℂ,ℂ × ℂ) C x.val (F.pull s) (g ∘ F.f) ?_).mpr ?_
  · change _ = F.onFunctions s.val
    rw [← hg]
    rfl
  rw [nhdsWithin,eventually_inf_principal]
  filter_upwards [F.tends.eventually hv,F.center] with p hp hc
  exact fun h => hp (hc h)

theorem on_power {s : Stalk y.val} (hs : s ∈ ideal D y.val ^ n) :
    F.pull s ∈ ideal C x.val ^ n := by
  have h : Ideal.map F.pull (ideal D y.val ^ n) ≤ ideal C x.val ^ n := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono F.on_ideal n
  exact Ideal.map_le_iff_le_comap.mp h hs

def jet (n : ℕ) : PointRing (E := ℂ × ℂ) D n y →+* PointRing (E := ℂ × ℂ) C n x :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp F.pull)
    (fun _ hs => Ideal.Quotient.eq_zero_iff_mem.mpr (F.on_power hs))

theorem jet_mk (n : ℕ) (s : Stalk y.val) :
    F.jet n (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (F.pull s) := rfl

end PointMap

end Infinitesimal
end
end ANNS.ChapterIV.SmoothCurve
