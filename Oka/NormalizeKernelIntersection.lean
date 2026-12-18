module

public import Oka.NormalizeLocalBranches

/-! Pointwise pullback kernels as intersections of the branches that pass through a point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (h : IsModification u)

namespace IsModification

theorem kernel_intersection (y : Fiber j p) :
    fibreKernel u y = ⨅ w : Points B y.val, branchIdeal (h.branchOver y w) := by
  ext x
  rw [Ideal.mem_iInf]
  change TraceTensor.alongHom u.ringMap p y x = 0 ↔ _
  constructor
  · intro e w
    rw [h.branchOver_kernel,RingHom.mem_ker,RingHom.comp_apply,e,map_zero]
  intro e
  apply branch_detects h.source
  intro w
  have hw := e w
  rw [h.branchOver_kernel,RingHom.mem_ker,RingHom.comp_apply] at hw
  rw [hw,map_zero]

theorem kernel_le_branch (y : Fiber j p) (z : Points A p) :
    fibreKernel u y ≤ branchIdeal z ↔ ∃ w : Points B y.val, h.branchOver y w = z := by
  rw [h.kernel_intersection y]
  constructor
  · intro e
    by_contra k
    obtain ⟨r,hr,t⟩ := branch_selector h.target z
    apply hr
    apply e
    rw [Ideal.mem_iInf]
    exact fun w => t _ fun he => k ⟨w,he⟩
  rintro ⟨w,rfl⟩
  exact iInf_le _ w

theorem component_of_le (y : Fiber j p) {z : Points A p} (e : fibreKernel u y ≤ branchIdeal z) :
    h.branchComponent p z = ConnectedComponents.mk y := by
  obtain ⟨w,rfl⟩ := (h.kernel_le_branch y z).mp e
  exact h.branchOver_component y w

include h

theorem kernel_sub_branch (y : Fiber j p) : ∃ z : Points A p, fibreKernel u y ≤ branchIdeal z := by
  let w : Points B y.val := ⟨lift h.source y.val,base_lift h.source y.val⟩
  exact ⟨h.branchOver y w,(h.kernel_le_branch y _).mpr ⟨w,rfl⟩⟩

theorem contains_kernel (z : Points A p) : ∃ y : Fiber j p, fibreKernel u y ≤ branchIdeal z := by
  obtain ⟨y,w,e⟩ := h.branches_cover z
  exact ⟨y,(h.kernel_le_branch y z).mpr ⟨w,e⟩⟩

theorem component_of_common (y v : Fiber j p) {z : Points A p}
    (i : fibreKernel u y ≤ branchIdeal z) (k : fibreKernel u v ≤ branchIdeal z) :
    y ∈ connectedComponent v :=
  ConnectedComponents.coe_eq_coe'.mp ((h.component_of_le y i).symm.trans (h.component_of_le v k))

theorem component_of_kernel_le (y v : Fiber j p) (e : fibreKernel u y ≤ fibreKernel u v) :
    y ∈ connectedComponent v := by
  obtain ⟨z,k⟩ := h.kernel_sub_branch v
  exact h.component_of_common y v (e.trans k) k

end IsModification
end Oka.Grauert.Normalize
