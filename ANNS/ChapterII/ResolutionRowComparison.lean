module

public import ANNS.ChapterII.ResolutionRowLift

/-! # ANNS II.3.47, II.3.49, II.3.80. Connecting homomorphisms computed by a compatible triple of acyclic resolutions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.ResolutionRow

universe u v w z

open HomologicalComplex ResolutionCycles ResolutionSign ShortComplex Horseshoe
attribute [local instance] DerivedSquare.proj1 DerivedSquare.proj2 DerivedSquare.proj3
variable {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type w} [Category.{z} D] [Abelian D]
    {S : ShortComplex C} {K : ShortComplex (CochainComplex C ℕ)}
variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    (hS : S.ShortExact) (a : S ⟶ (columns K).X 0)
    (r₁ : IsAcyclicResolution F K.X₁ a.τ₁)
    (r₂ : IsAcyclicResolution F K.X₂ a.τ₂)
    (r₃ : IsAcyclicResolution F K.X₃ a.τ₃)

abbrev diagram : K.map (F.mapHomologicalComplex _) ⟶ imageSequence F ⟨S,hS⟩ :=
  (F.mapHomologicalComplex _).mapShortComplex.map (comparison F hS a r₁ r₂ r₃)

theorem left_compare (q : ℕ) :
    (canonical F r₁ q).hom ≫ homologyMap (diagram F hS a r₁ r₂ r₃).τ₁ q =
      (compareLeft F ⟨S,hS⟩ q).hom :=
  canonical_lift F r₁ (left ⟨S,hS⟩) (comparison F hS a r₁ r₂ r₃).τ₁
    (comparison_left F hS a r₁ r₂ r₃) q

theorem right_compare (q : ℕ) :
    (canonical F r₃ q).hom ≫ homologyMap (diagram F hS a r₁ r₂ r₃).τ₃ q =
      (compareRight F ⟨S,hS⟩ q).hom :=
  canonical_lift F r₃ (right ⟨S,hS⟩) (comparison F hS a r₁ r₂ r₃).τ₃
    (comparison_right F hS a r₁ r₂ r₃) q

include r₂ in
theorem boundary_compare (e : (K.map (F.mapHomologicalComplex _)).ShortExact) (q : ℕ) :
    derivedBoundary F hS q ≫ (canonical F r₁ (q+1)).hom =
      (canonical F r₃ q).hom ≫ e.δ q (q+1) rfl := by
  let t := diagram F hS a r₁ r₂ r₃
  have h₁ := left_compare F hS a r₁ r₂ r₃ (q+1)
  have h₃ := right_compare F hS a r₁ r₂ r₃ q
  have : IsIso (homologyMap t.τ₁ (q+1)) := by
    have g : homologyMap t.τ₁ (q+1) =
        (canonical F r₁ (q+1)).inv ≫ (compareLeft F ⟨S,hS⟩ (q+1)).hom := by
      rw [← h₁,Iso.inv_hom_id_assoc]
    rw [g]
    infer_instance
  rw [← cancel_mono (homologyMap t.τ₁ (q+1)),Category.assoc,Category.assoc,h₁,
    HomologySequence.δ_naturality t e (image_shortExact ⟨S,hS⟩ F) q (q+1) rfl,← Category.assoc,h₃]
  exact compare_boundary F ⟨S,hS⟩ q

end ANNS.ChapterII.ResolutionRow
