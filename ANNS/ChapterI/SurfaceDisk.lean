module

public import ANNS.ChapterI.CellEuclideanDisk
public import ANNS.ChapterI.SurfacePresentation
public import ANNS.ChapterI.TorusDeckGroup

/-! # ANNS I.7.7 — Euclidean disc gluing and presentation at every point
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

/-- Full gluing property. The only matching equations concern boundary
points of the Euclidean closed disc. -/
theorem disk_descend (a : C(X,Y)) (b : C(Disk,Y))
    (onRim : ∀ z : Circle,b (rim z) = a (attaching p z)) :
    ∃! u : C(Filled p,Y), (∀ x,u (base x) = a x) ∧ ∀ z,u (discMap p z) = b z := by
  let F : Filled p → Y
    | base x => a x
    | tip _ => b (polar (1,1))
    | band z t _ _ => b (polar (z,t))
  have eq (z : Circle) (t : I) : F (ray (attaching p) apex z t) = b (polar (z,t)) := by
    by_cases ht : t = 0
    · subst t;rw [polar_zero,ray_zero,onRim]
    by_cases hk : t = 1
    · subst t
      rw [ray_one]
      exact congrArg b (show polar (1,1) = polar (z,1) from Subtype.ext (by simp [polar]))
    rw [ray_band z t ht hk]
  have hd (z : Disk) : F (discMap p z) = b z := by
    obtain ⟨⟨z,t⟩,rfl⟩ := polar_quotient.surjective z
    rw [discMap_polar]
    exact eq z t
  have hc : Continuous F := by
    rw [(joint_quotient p).continuous_iff]
    apply continuous_sum_dom.mpr
    refine ⟨a.continuous,?_⟩
    change Continuous (fun z ↦ F (discMap p z))
    rw [funext hd]
    exact b.continuous
  refine ⟨⟨F,hc⟩,⟨fun _ ↦ rfl,hd⟩,?_⟩
  rintro u ⟨ha,hb⟩
  apply ContinuousMap.ext
  intro z
  obtain ⟨y,rfl⟩ := (joint_quotient p).surjective z
  cases y with
  | inl x => exact ha x
  | inr d => exact (hb d).trans (hd d).symm

namespace Surface

def surfaceGroup (g : ℕ) (e : X ≃ₜ Model g) (x : X) : Pi1 X x ≃* GroupOf g :=
  example_I_7_7 g e.toHomotopyEquiv x

/-- In genus zero the presentation is empty, hence every loop is null. -/
theorem genus_zero (e : X ≃ₜ Model 0) (x : X) : Subsingleton (Pi1 X x) := by
  have h : MonoidHom.id (GroupOf 0) = (1 : GroupOf 0 →* GroupOf 0) := by
    apply PresentedGroup.ext
    intro j
    exact Fin.elim0 j.1
  refine ⟨fun a b ↦ (surfaceGroup 0 e x).injective ?_⟩
  have hu (z : GroupOf 0) : z = 1 := DFunLike.congr_fun h z
  exact (hu _).trans (hu _).symm

end Surface

end ANNS.AlgebraicTopology.Cell
