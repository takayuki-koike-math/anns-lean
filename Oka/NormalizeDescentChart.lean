module

public import Oka.NormalizeDescentOpen
public import Oka.LerayExterior

/-! Local biholomorphy on the open set of descent for a finite surjection. -/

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

open Locality SteinFactor

/-- On an open set of finite fibres, descent forces the map itself
to be a biholomorphism. -/
theorem chart_of_descent [T2Space X] [LocallyCompactSpace X] [T2Space Y] [NormalSpace Y]
    (t : Function.Surjective j) (c : IsProperMap j)
    (d : ∀ x ∈ U, DescendsAt u x) (h : ∀ x ∈ U, (Fiber j x).Finite) :
    Chart (onOpen B (pre j U)) (onOpen A U) (part j U) := by
  have l := full_open t d
  have hi : Function.Injective (part j U) := by
    intro x y e
    exact Subtype.ext (Leray.finite_single ((d _ y.property).connected t)
      (h _ y.property) _ _ (congrArg Subtype.val e) rfl)
  have hp := sub_proper c U
  let e : pre j U ≃ₜ U := (Equiv.ofBijective _ ⟨hi,l.onto⟩).toHomeomorphOfContinuousClosed
    hp.continuous hp.isClosedMap
  have i : part j U ≫ hom e.symm = 𝟙 _ := by ext1 x; exact e.symm_apply_apply x
  have v : Grauert.Map (onOpen B (pre j U)) (onOpen B (pre j U)) (part j U ≫ hom e.symm) := by
    rw [i]
    exact Grauert.Map.id _
  exact biholomorphic (e := e) (sub_map u U) (l.descend _ v)
end Oka.Grauert.Normalize
