module

public import ANNS.ChapterII.LocalDRFlat
public import ANNS.ChapterII.LocalDRCompare

/-! # ANNS II.3.65, II.3.73. The support computed by germs agrees with the closure of the nonzero fibers. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

namespace Forms
open BundleConnection.Primal NativePrimalPresheaf Bundle
variable {r : ℕ} {F : X → Type} [∀ x,NormedAddCommGroup (F x)]
    [∀ x,NormedSpace ℝ (F x)] [∀ x,NormedSpace ℂ (F x)] [∀ x,IsScalarTower ℝ ℂ (F x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) F)] [FiberBundle (Fin r → ℂ) F]
    [VectorBundle ℂ (Fin r → ℂ) F]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) F)

omit [T2Space X] [SigmaCompactSpace X] in
theorem vanishes (p : ℕ) (s : Open.Space A ⊤ p) (U : Opens X) :
    (presheaf A p).restriction U ⊤ le_top s = 0 ↔ ∀ x ∈ U, s.val x = 0 := by
  change Open.restriction A U ⊤ le_top s = 0 ↔ _
  constructor
  · intro h x hx
    rw [← Open.restriction_apply A U ⊤ le_top s hx,h]
    rfl
  · intro h
    exact Open.ext A fun x hx ↦ (Open.restriction_apply A U ⊤ le_top s hx).trans (h x hx)

theorem support_eq (p : ℕ) (s : Open.Space A ⊤ p) :
    (weights A p).support s = closure {x | s.val x ≠ 0} := by
  apply Set.Subset.antisymm
  · apply ((weights A p).supported_iff s _ isClosed_closure).mpr
    apply (vanishes A p s _).mpr
    exact fun _ hx ↦ Classical.byContradiction fun h ↦ hx (subset_closure h)
  · apply closure_minimal _ ((weights A p).support_closed s)
    intro x hx
    by_contra e
    have h := ((weights A p).supported_iff s _ ((weights A p).support_closed s)).mp
      Set.Subset.rfl
    exact hx ((vanishes A p s _).mp h x e)

/-- Compactly supported native forms, as a submodule of the original smooth forms. -/
def compact (p : ℕ) : Submodule ℂ (BundleConnection.Primal.Forms A p) :=
  ((weights A p).compact).comap (Open.globalEquiv A p).symm.toLinearMap

theorem mem_compact (p : ℕ) (s : BundleConnection.Primal.Forms A p) :
    s ∈ compact A p ↔ IsCompact (closure {x | s.val x ≠ 0}) := by
  change IsCompact ((weights A p).support ((Open.globalEquiv A p).symm s)) ↔ _
  rw [support_eq]
  rfl

def compactEquiv (p : ℕ) : (weights A p).compact ≃ₗ[ℂ] compact A p where
  toFun s := ⟨Open.globalEquiv A p s.val,s.property⟩
  invFun s := ⟨(Open.globalEquiv A p).symm s.val,s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Forms

end ANNS.ChapterII.LocalDeRham
