module

public import Oka.NormalizePrimeKernels

/-! When the number of geometric components is the number of minimal primes. -/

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

theorem injective_iff_kernels (p : X) :
    Function.Injective (h.branchComponent p) ↔ ∀ y : Fiber j p, (fibreKernel u y).IsPrime := by
  constructor
  · intro i y
    rw [h.kernel_prime_iff]
    intro w z
    exact i ((h.branchOver_component y w).trans (h.branchOver_component y z).symm)
  intro d w z e
  obtain ⟨y,hy⟩ := h.contains_kernel w
  obtain ⟨v,hv⟩ := h.contains_kernel z
  rw [h.component_of_le y hy,h.component_of_le v hv] at e
  have k := (h.same_iff_kernel d y v).mp (ConnectedComponents.coe_eq_coe'.mp e)
  apply (branchIdeal_le h.target).mp
  exact le_of_eq (((kernel_le_minimal (d y) (branch_minimal h.target w) hy).symm.trans k).trans
    (kernel_le_minimal (d v) (branch_minimal h.target z) hv))

def branchesEquiv (d : ∀ y : Fiber j p, (fibreKernel u y).IsPrime) :
    Points A p ≃ ConnectedComponents (Fiber j p) :=
  Equiv.ofBijective _ ⟨(h.injective_iff_kernels p).mpr d,h.branchComponent_onto p⟩

def primesEquiv (d : ∀ y : Fiber j p, (fibreKernel u y).IsPrime) :
    ConnectedComponents (Fiber j p) ≃ minimalPrimes (baseStalk A p) :=
  (h.branchesEquiv d).symm.trans (minimalEquiv h.target p)

theorem primesEquiv_mk (d : ∀ y : Fiber j p, (fibreKernel u y).IsPrime) (y : Fiber j p) :
    (h.primesEquiv d (ConnectedComponents.mk y)).val = fibreKernel u y := by
  obtain ⟨z,hz⟩ := h.kernel_sub_branch y
  have i : h.branchesEquiv d z = ConnectedComponents.mk y := h.component_of_le y hz
  rw [primesEquiv,Equiv.trans_apply,← i,Equiv.symm_apply_apply]
  exact (kernel_le_minimal (d y) (branch_minimal h.target z) hz).symm

include h

theorem exact_count_iff (p : X) :
    Nat.card (ConnectedComponents (Fiber j p)) = (minimalPrimes (baseStalk A p)).ncard ↔
      ∀ y : Fiber j p, (fibreKernel u y).IsPrime := by
  refine ⟨fun e => ?_,fun d => Nat.card_congr (h.primesEquiv d)⟩
  have : Finite (Points A p) := ((finite_over h.target).finite p).to_subtype
  apply (h.injective_iff_kernels p).mp
  exact ((Nat.bijective_iff_surjective_and_card (h.branchComponent p)).mpr
    ⟨h.branchComponent_onto p,(Nat.card_congr (minimalEquiv h.target p)).trans e.symm⟩).1

theorem connected_iff_kernels (d : ∀ y : Fiber j p, (fibreKernel u y).IsPrime) :
    _root_.IsConnected (Fiber j p) ↔ IsDomain (baseStalk A p) := by
  have e := ((h.branchesEquiv d).symm.subsingleton_congr.trans (single_iff_domain h.target))
  exact ⟨fun i => e.mp ((preconnected_iff_components _).mp i.2),h.connected_of_domain⟩

end IsModification
end Oka.Grauert.Normalize
