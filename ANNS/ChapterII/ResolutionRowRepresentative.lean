module

public import ANNS.ChapterII.ResolutionRowElement

/-! # ANNS II.3.47, II.3.49, II.3.80. Lift and differentiate, without an exactness assumption on the three chosen complexes. -/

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

open MayerVietoris (cocycleClass)
open HomologicalComplex ResolutionCycles ResolutionSign ShortComplex Horseshoe
attribute [local instance] DerivedSquare.proj1 DerivedSquare.proj2 DerivedSquare.proj3
variable {C : Type u} [Category.{v} C] [Abelian C]
    {S : ShortComplex C} {K : ShortComplex (CochainComplex C ℕ)}
variable [EnoughInjectives C] (F : C ⥤ AddCommGrpCat.{w}) [F.Additive] [PreservesFiniteLimits F]
    (hS : S.ShortExact) (a : S ⟶ (columns K).X 0)
    (r₁ : IsAcyclicResolution F K.X₁ a.τ₁)
    (r₂ : IsAcyclicResolution F K.X₂ a.τ₂)
    (r₃ : IsAcyclicResolution F K.X₃ a.τ₃)

include r₂ in
/-- It suffices to lift this one cocycle. Exactness of the row of resolutions,
even after taking sections, is not required. -/
theorem boundary_lift (q : ℕ)
    (c : (applied F K.X₃).X q) (hc : (applied F K.X₃).d q (q+1) c = 0)
    (b : (applied F K.X₂).X q) (hb : F.map (K.g.f q) b = c)
    (u : (applied F K.X₁).X (q+1)) (hu : F.map (K.f.f (q+1)) u = (applied F K.X₂).d q (q+1) b)
    (hz : (applied F K.X₁).d (q+1) (q+2) u = 0)
    (x : (F.rightDerived q).obj S.X₃)
    (hx : (canonical F r₃ q).hom x = cocycleClass (applied F K.X₃) q c hc) :
    (canonical F r₁ (q+1)).hom (derivedBoundary F hS q x) =
      cocycleClass (applied F K.X₁) (q+1) u hz := by
  let t := diagram F hS a r₁ r₂ r₃
  have h₁ := left_compare F hS a r₁ r₂ r₃ (q+1)
  have h₃ := right_compare F hS a r₁ r₂ r₃ q
  have : IsIso (homologyMap t.τ₁ (q+1)) := by
    have g : homologyMap t.τ₁ (q+1) =
        (canonical F r₁ (q+1)).inv ≫ (compareLeft F ⟨S,hS⟩ (q+1)).hom := by
      rw [← h₁,Iso.inv_hom_id_assoc]
    rw [g]
    infer_instance
  apply (AddCommGrpCat.mono_iff_injective (homologyMap t.τ₁ (q+1))).mp inferInstance
  refine (ConcreteCategory.congr_hom h₁ (derivedBoundary F hS q x)).trans ?_
  refine (ConcreteCategory.congr_hom (compare_boundary F ⟨S,hS⟩ q) x).trans ?_
  have hx' : (compareRight F ⟨S,hS⟩ q).hom x =
      homologyMap t.τ₃ q (cocycleClass (applied F K.X₃) q c hc) :=
    (ConcreteCategory.congr_hom h₃ x).symm.trans (congrArg (homologyMap t.τ₃ q) hx)
  rw [AddCommGrpCat.comp_apply,hx']
  exact target_lift t (image_shortExact ⟨S,hS⟩ F) q c hc b hb u hu hz

end ANNS.ChapterII.ResolutionRow
