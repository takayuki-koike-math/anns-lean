module

public import ANNS.ChapterI.SurfaceBoundary

/-! # ANNS I.7.7 — the polygon as a quotient of a single Euclidean disc
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology unitInterval
open scoped Classical

namespace ANNS.AlgebraicTopology.Cell


variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

open Cylinder Cylinder.Space Metric

variable {x : X} (p : Path x x)

theorem disc_quotient (hp : IsQuotientMap p) : IsQuotientMap (discMap p) := by
  have h (t : I) : discMap p (rim (once t)) = base (p t) :=
    (discMap_rim p _).trans (congrArg base (congrFun (attaching_once p) t))
  refine ⟨isCoinducing_iff.mpr ?_,?_⟩
  · intro s
    refine ⟨fun hs ↦ ?_,fun hs ↦ hs.preimage (discMap p).continuous⟩
    apply (isCoinducing_iff.mp (joint_quotient p).isCoinducing s).mp
    refine isOpen_sum_iff.mpr ⟨?_,hs⟩
    change IsOpen (base ⁻¹' s)
    apply (isCoinducing_iff.mp hp.isCoinducing _).mp
    rw [← preimage_comp,show base ∘ p = discMap p ∘ (rim ∘ once) from (funext h).symm,
      preimage_comp]
    exact hs.preimage (show Continuous (rim ∘ once) by unfold rim;fun_prop)
  · intro z
    obtain ⟨y,rfl⟩ := (joint_quotient p).surjective z
    cases y with
    | inl y => obtain ⟨t,rfl⟩ := hp.surjective y; exact ⟨_,h t⟩
    | inr d => exact ⟨d,rfl⟩

theorem discMap_eq_iff (z w : Disk) : discMap p z = discMap p w ↔
    z = w ∨ ∃ a b : Circle,z = rim a ∧ w = rim b ∧ attaching p a = attaching p b := by
  constructor
  · obtain ⟨⟨a,t⟩,rfl⟩ := polar_quotient.surjective z
    obtain ⟨⟨b,u⟩,rfl⟩ := polar_quotient.surjective w
    rw [discMap_polar,discMap_polar]
    change ray (attaching p) apex a t = ray (attaching p) apex b u → _
    intro he
    by_cases ht : t = 0
    · subst t
      rw [ray_zero] at he
      by_cases hu : u = 0
      · subst u
        rw [ray_zero] at he
        exact Or.inr ⟨a,b,polar_zero _,polar_zero _,Space.base.inj he⟩
      · simp [ray,hu] at he
        split at he <;> contradiction
    left
    by_cases hk : t = 1
    · subst t
      rw [ray_one] at he
      by_cases hu : u = 1
      · subst u
        exact Subtype.ext (by simp [polar])
      · simp [ray,hu] at he
        split at he <;> contradiction
    rw [ray_band a t ht hk] at he
    unfold ray at he
    split_ifs at he
    cases he
    rfl
  · rintro (rfl | ⟨a,b,rfl,rfl,h⟩)
    · rfl
    · rw [discMap_rim,discMap_rim,h]

namespace Surface
open Rose

/-- Exactly the boundary identifications, stated using positions in
the cyclic path. No interior points are glued. -/
def Identified (g : ℕ) (z w : Disk) : Prop :=
  z = w ∨ ∃ s t : I,z = rim (once s) ∧ w = rim (once t) ∧
    spell (boundary g) s = spell (boundary g) t

def polygon (g : ℕ) : C(Disk,Model g) := discMap (spell (boundary g))

theorem quotient_polygon (g : ℕ) : IsQuotientMap (polygon g) :=
  disc_quotient _ (quotient_boundary g)

theorem polygon_eq_iff (g : ℕ) (z w : Disk) :
    polygon g z = polygon g w ↔ Identified g z w := by
  rw [polygon,discMap_eq_iff,Identified]
  apply or_congr Iff.rfl
  have h (t : I) : attaching (spell (boundary g)) (once t) = spell (boundary g) t :=
    congrFun (attaching_once _) t
  constructor
  · rintro ⟨a,b,rfl,rfl,he⟩
    obtain ⟨s,rfl⟩ := once_quotient.surjective a
    obtain ⟨t,rfl⟩ := once_quotient.surjective b
    exact ⟨s,t,rfl,rfl,by rwa [h,h] at he⟩
  · rintro ⟨s,t,rfl,rfl,he⟩
    exact ⟨_,_,rfl,rfl,by rw [h,h,he]⟩

def polygonHomeomorph (g : ℕ) (q : C(Disk,X)) (hq : IsQuotientMap q)
    (he : ∀ z w,q z = q w ↔ Identified g z w) : X ≃ₜ Model g := by
  have eq : Setoid.ker q = Setoid.ker (polygon g) := by
    ext z w
    exact (he z w).trans (polygon_eq_iff g z w).symm
  have h := hq.homeomorph
  rw [eq] at h
  exact h.symm.trans (quotient_polygon g).homeomorph

/-- For a Hausdorff target only a continuous surjection with the stated
identifications is needed. This gives the fundamental group at every point. -/
def group_of_polygon [T2Space X] (g : ℕ) (q : C(Disk,X)) (hq : Surjective q)
    (he : ∀ z w,q z = q w ↔ Identified g z w) (x : X) : Pi1 X x ≃* GroupOf g :=
  surfaceGroup g (polygonHomeomorph g q (q.continuous.isClosedMap.isQuotientMap q.continuous hq) he) x

end Surface

end ANNS.AlgebraicTopology.Cell
