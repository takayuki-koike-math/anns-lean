module

public import Oka.NormalizeModificationLift
public import Oka.NormalizeModificationComponents
public import Oka.NormalizeAlongComposition

/-! A component is sent to the kernel of the actual local pullback at any of its points. -/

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
variable (h : IsModification u) (n : Normal B)

namespace IsModification

theorem componentsMinimal_mk (y : Fiber j p) :
    (h.componentsMinimal n p (ConnectedComponents.mk y)).val =
      RingHom.ker (TraceTensor.alongHom u.ringMap p y) := by
  let z := h.componentsEquiv n p (ConnectedComponents.mk y)
  have i : h.toNormalization n y.val = z.val := (h.componentsEquiv_mk n y).symm
  change RingHom.ker (branchMap z) = _
  exact (along_kernel (h.lifted n) u (projectionMap A) (h.over n) y z i
    (normalized_domain h.target z.val).1).symm

include h n

theorem kernel_minimal (y : Fiber j p) :
    RingHom.ker (TraceTensor.alongHom u.ringMap p y) ∈ minimalPrimes (baseStalk A p) := by
  rw [← h.componentsMinimal_mk n y]
  exact Subtype.property _

theorem kernel_surjective {P : Ideal (baseStalk A p)}
    (hp : P ∈ minimalPrimes (baseStalk A p)) :
    ∃ y : Fiber j p, RingHom.ker (TraceTensor.alongHom u.ringMap p y) = P := by
  obtain ⟨z,hz⟩ := (h.componentsMinimal n p).surjective ⟨P,hp⟩
  obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe z
  exact ⟨y,(h.componentsMinimal_mk n y).symm.trans (congrArg Subtype.val hz)⟩

theorem same_component_iff (y z : Fiber j p) :
    y ∈ connectedComponent z ↔ RingHom.ker (TraceTensor.alongHom u.ringMap p y) =
      RingHom.ker (TraceTensor.alongHom u.ringMap p z) := by
  rw [← ConnectedComponents.coe_eq_coe',← h.componentsMinimal_mk n y,
    ← h.componentsMinimal_mk n z,Subtype.val_inj,(h.componentsMinimal n p).injective.eq_iff]

end IsModification
end Oka.Grauert.Normalize
