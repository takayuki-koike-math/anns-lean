module

public import Oka.NormalizeSeparatedBranches

/-! Fibrewise local irreducibility suffices for the exact count and kernel tests. -/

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

variable (d : ∀ y : Fiber j p, IsDomain (baseStalk B y.val))

include d

omit h [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem prime_of_domain (u : Grauert.Map B A j) (y : Fiber j p) :
    (fibreKernel u y).IsPrime := by
  have := d y
  exact RingHom.ker_isPrime (TraceTensor.alongHom u.ringMap p y)

include h

def fibreHomeomorph : Fiber (projection B ≫ j) p ≃ₜ Fiber j p := by
  have i : Function.Injective (sourceFibre B j p) := by
    intro y v e
    have r : v.val.base = y.val.base := (congrArg Subtype.val e).symm
    have k := (single_iff_domain h.source).mpr (d (sourceFibre B j p y))
    have t : (⟨y.val,rfl⟩ : Points B (sourceFibre B j p y).val) = ⟨v.val,r⟩ :=
      k.elim _ _
    exact Subtype.ext (congrArg (fun s : Points B (sourceFibre B j p y).val => s.val) t)
  have : CompactSpace (Fiber (projection B ≫ j) p) := isCompact_iff_compactSpace.mp
    (h.normalize_source.proper.isCompact_preimage (isCompact_singleton (x := p)))
  exact (Equiv.ofBijective _ ⟨i,sourceFibre_onto h.source j p⟩).toHomeomorphOfContinuousClosed
    (sourceFibre_cont B j p) (sourceFibre_cont B j p).isClosedMap

theorem components_of_domains :
    Nat.card (ConnectedComponents (Fiber j p)) = (minimalPrimes (baseStalk A p)).ncard :=
  (h.exact_count_iff p).mpr (prime_of_domain d u)

theorem connected_of_domains :
    _root_.IsConnected (Fiber j p) ↔ IsDomain (baseStalk A p) :=
  h.connected_iff_kernels (prime_of_domain d u)

theorem same_of_domains (y z : Fiber j p) :
    y ∈ connectedComponent z ↔ fibreKernel u y = fibreKernel u z :=
  h.same_iff_kernel (prime_of_domain d u) y z

end IsModification
end Oka.Grauert.Normalize
