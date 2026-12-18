module

public import Oka.NormalizeKernelChains

/-! Exact local criterion for no merging of branches over an individual point. -/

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

include h

theorem kernel_minimal_iff (y : Fiber j p) :
    fibreKernel u y ∈ minimalPrimes (baseStalk A p) ↔ (fibreKernel u y).IsPrime := by
  refine ⟨fun i => i.1.1,?_⟩
  intro i
  obtain ⟨z,e⟩ := contains_branch h.target _ i
  obtain ⟨w,k⟩ := h.kernel_sub_branch y
  have he := (branchIdeal_le h.target).mp (e.trans k)
  subst w
  rw [le_antisymm k e]
  exact branch_minimal h.target z

theorem kernel_prime_iff (y : Fiber j p) :
    (fibreKernel u y).IsPrime ↔ ∀ w z : Points B y.val, h.branchOver y w = h.branchOver y z := by
  constructor
  · intro i w z
    obtain ⟨b,r⟩ := contains_branch h.target _ i
    have e (v : Points B y.val) : b = h.branchOver y v :=
      (branchIdeal_le h.target).mp
        (r.trans ((h.kernel_le_branch y _).mpr ⟨v,rfl⟩))
    exact (e w).symm.trans (e z)
  intro i
  let z : Points B y.val := ⟨lift h.source y.val,base_lift h.source y.val⟩
  have e : fibreKernel u y = branchIdeal (h.branchOver y z) := by
    rw [h.kernel_intersection]
    refine le_antisymm (iInf_le _ z) (le_iInf fun w => ?_)
    exact le_of_eq (congrArg branchIdeal (i z w))
  rw [e]
  exact branchIdeal_prime h.target _

omit h [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem kernel_le_minimal {y : Fiber j p} (d : (fibreKernel u y).IsPrime)
    {P : Ideal (baseStalk A p)} (hp : P ∈ minimalPrimes (baseStalk A p))
    (e : fibreKernel u y ≤ P) : fibreKernel u y = P :=
  le_antisymm e (hp.2 ⟨d,bot_le⟩ e)

theorem same_iff_kernel (d : ∀ y : Fiber j p, (fibreKernel u y).IsPrime) (y z : Fiber j p) :
    y ∈ connectedComponent z ↔ fibreKernel u y = fibreKernel u z := by
  refine ⟨fun e => ?_,fun i => h.component_of_kernel_le y z i.le⟩
  have r := (h.same_iff_chain y z).mp e
  clear e
  induction r with
  | refl => rfl
  | tail _ i ih =>
    obtain ⟨P,hp,hy,hz⟩ := i
    exact ih.trans ((kernel_le_minimal (d _) hp hy).trans (kernel_le_minimal (d _) hp hz).symm)

end IsModification
end Oka.Grauert.Normalize
