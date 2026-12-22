module

public import ANNS.ChapterIII.TowerIdentitySupport

/-! # ANNS III.2.72. Extending locally finite towers by the identity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 245000
set_option maxRecDepth 5600

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Modification Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings
attribute [local instance] OpenLift.incl_open Square.immersion

variable {R T S G L N M : LocRingSpC}
  {i : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
  {W : Set R.space}
  {ρ : S ⟶ T} {π : G ⟶ R} {σ : L ⟶ T} {τ : N ⟶ R}

namespace Extend

/-- An extension with specified identifications on the open chart and its complement chart. -/
structure Patch (i : T ⟶ R) (b : M ⟶ R) (ρ : S ⟶ T) where
  obj : LocRingSpC
  map : obj ⟶ R
  inner : Square i ρ map
  outer : Square b (𝟙 M) map

variable {b : M ⟶ R} [LocallyRingedSpace.IsOpenImmersion b.val]
  (hc : ∀ x : R.space, x ∈ range i.val.base ∨ x ∈ range b.val.base)
namespace Patch
variable (D : Patch i b ρ) (E : Patch i b σ) (f : S ⟶ L) (hf : f ≫ σ = ρ)
omit [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion b.val] in
theorem ext {u v : D.obj ⟶ N}
    (h : D.inner.lift ≫ u = D.inner.lift ≫ v)
    (k : D.outer.lift ≫ u = D.outer.lift ≫ v)
    (cov : ∀ x : R.space, x ∈ range i.val.base ∨ x ∈ range b.val.base) :
    u = v := hom_ext _ _ (D.inner.cover D.outer cov) h k

def lift : D.obj ⟶ E.obj := (morphism D.inner E.inner D.outer E.outer hc f hf).choose

omit [LocallyRingedSpace.IsOpenImmersion i.val] in
theorem left : D.inner.lift ≫ lift hc D E f hf = f ≫ E.inner.lift :=
  (morphism D.inner E.inner D.outer E.outer hc f hf).choose_spec.1

omit [LocallyRingedSpace.IsOpenImmersion i.val] in
theorem right : D.outer.lift ≫ lift hc D E f hf = E.outer.lift :=
  (morphism D.inner E.inner D.outer E.outer hc f hf).choose_spec.2.1

omit [LocallyRingedSpace.IsOpenImmersion i.val] in
theorem down : lift hc D E f hf ≫ E.map = D.map :=
  (morphism D.inner E.inner D.outer E.outer hc f hf).choose_spec.2.2

def innerSquare : Square E.inner.lift f (lift hc D E f hf) where
  lift := D.inner.lift
  immersion := D.inner.immersion
  comm := left hc D E f hf
  full := by rw [D.inner.full,E.inner.full,← down hc D E f hf];rfl

def outerSquare : Square E.outer.lift (𝟙 M) (lift hc D E f hf) where
  lift := D.outer.lift
  immersion := D.outer.immersion
  comm := by rw [Category.id_comp,right]
  full := by rw [D.outer.full,E.outer.full,← down hc D E f hf];rfl

end Patch
end Extend

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
