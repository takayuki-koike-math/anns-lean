module

public import ANNS.ChapterIII.ParallelLocalModel
public import ANNS.ChapterIII.IdentityLocalTower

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
  {i : T ⟶ R}
  {W : Set R.space}
  {ρ : S ⟶ T} {π : G ⟶ R} {σ : L ⟶ T} {τ : N ⟶ R}

variable {b : M ⟶ R} [LocallyRingedSpace.IsOpenImmersion b.val]

namespace Extend

/-- Two extensions agree on an overlap because the second chart is an isomorphism. -/
theorem cancel_right (B : Square b (𝟙 M) π) {u v : N ⟶ G}
    {j : N ⟶ M} (a : u ≫ π = j ≫ b) (c : v ≫ π = j ≫ b) : u = v := by
  have f (w : N ⟶ G) (h : w ≫ π = j ≫ b) : j ≫ B.lift = w := by
    obtain ⟨e,he⟩ := B.factor w (by
      rw [h]
      rintro _ ⟨x,rfl⟩
      exact ⟨j.val.base x,rfl⟩)
    have := OpenLift.mono b
    have q : e = j := (cancel_mono b).mp (by
      calc
        e ≫ b = (e ≫ B.lift) ≫ π := by rw [Category.assoc, B.on_id]
        _ = j ≫ b := by rw [he,h])
    rwa [← q]
  exact (f _ a).symm.trans (f _ c)

/-- Extend a map between two modifications across the identity chart. -/
theorem morphism (D : Square i ρ π) (E : Square i σ τ)
    (B : Square b (𝟙 M) π) (C : Square b (𝟙 M) τ)
    (hc : ∀ x : R.space, x ∈ range i.val.base ∨ x ∈ range b.val.base)
    (f : S ⟶ L) (hf : f ≫ σ = ρ) :
    ∃ F : G ⟶ N, D.lift ≫ F = f ≫ E.lift ∧ B.lift ≫ F = C.lift ∧ F ≫ τ = π := by
  have h : (f ≫ E.lift) ≫ τ = D.lift ≫ π := by
    rw [Category.assoc, E.comm, ← Category.assoc, hf, D.comm]
  obtain ⟨F,⟨g,k⟩,_⟩ := glue D.lift B.lift (D.cover B hc) (f ≫ E.lift) C.lift (by
    intro X r s _ _ e
    refine cancel_right C (j := s) ?_ ?_
    · rw [Category.assoc,h,← Category.assoc,e,Category.assoc,B.on_id]
    · rw [Category.assoc,C.on_id])
  exact ⟨F,g,k,hom_ext D.lift B.lift (D.cover B hc)
    (by rw [← Category.assoc,g,h]) (by rw [← Category.assoc,k,C.on_id,B.on_id])⟩

/-- Extensions by identity of the same map are uniquely isomorphic over the base. -/
theorem compare (D : Square i ρ π) {τ : N ⟶ R} (E : Square i ρ τ)
    (B : Square b (𝟙 M) π) (C : Square b (𝟙 M) τ)
    (hc : ∀ x : R.space, x ∈ range i.val.base ∨ x ∈ range b.val.base) :
    ∃ e : G ≅ N, e.hom ≫ τ = π := by
  obtain ⟨F,g,k,p⟩ := morphism D E B C hc (𝟙 S) (Category.id_comp _)
  obtain ⟨H,l,m,_⟩ := morphism E D C B hc (𝟙 S) (Category.id_comp _)
  rw [Category.id_comp] at g l
  exact ⟨⟨F,H,hom_ext _ _ (D.cover B hc)
    (by rw [← Category.assoc,g,l,Category.comp_id])
    (by rw [← Category.assoc,k,m,Category.comp_id]),
    hom_ext _ _ (E.cover C hc)
    (by rw [← Category.assoc,l,g,Category.comp_id])
    (by rw [← Category.assoc,m,k,Category.comp_id])⟩,p⟩

end Extend

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
