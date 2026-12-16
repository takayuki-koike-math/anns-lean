module

public import ANNS.ChapterII.DerivedSquareLink

/-! # ANNS II.3.49, II.3.69. Homotopy uniqueness from any exact resolution into an injective one. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.DerivedAcross

universe c b d hc hb hd

open HomologicalComplex ResolutionCycles ResolutionSign
variable {C : Type c} [Category.{hc} C] [Abelian C]
    {B : Type b} [Category.{hb} B] [Abelian B]
    {D : Type d} [Category.{hd} D] [Abelian D]

variable {K : CochainComplex C ℕ} {X Y : C} {a : X ⟶ K.X 0}
    (h₀ : ExactPair a (K.d 0 1)) (h : ∀ i, K.ExactAt (i+1))
    (J : InjectiveResolution Y) (φ ψ : K ⟶ J.cocomplex)

include h₀ h in
theorem homotopy (he : a ≫ φ.f 0 = a ≫ ψ.f 0) :
    Nonempty (Homotopy φ ψ) := by
  let e := φ - ψ
  have eh : a ≫ e.f 0 = 0 := by
    change a ≫ (φ.f 0 - ψ.f 0) = 0
    rw [Preadditive.comp_sub,he,sub_self]
  obtain ⟨_,ha⟩ := h₀
  let g := ha.descToInjective _ eh
  have hg : K.d 0 1 ≫ g = e.f 0 := ha.comp_descToInjective _ _
  have hs := fun i ↦ (K.exactAt_iff' i (i+1) (i+2) (by simp) (by simp)).mp (h i)
  have hb : K.d 0 1 ≫ (e.f 1 - g ≫ J.cocomplex.d 0 1) = 0 := by
    rw [Preadditive.comp_sub,← Category.assoc,hg,e.comm,sub_self]
  refine ⟨Homotopy.equivSubZero.invFun (Homotopy.mkCoinductive e g hg.symm
    ((hs 0).descToInjective _ hb) ?_ ?_)⟩
  · erw [(hs 0).comp_descToInjective _ hb,add_sub_cancel]
  · rintro i ⟨v,w,hw⟩
    have hz : K.d (i+1) (i+2) ≫ (e.f (i+2) - w ≫ J.cocomplex.d (i+1) (i+2)) = 0 := by
      rw [Preadditive.comp_sub,← e.comm,hw,Preadditive.add_comp,
        Category.assoc,Category.assoc,d_comp_d,comp_zero,zero_add,sub_self]
    refine ⟨(hs (i+1)).descToInjective _ hz,?_⟩
    change e.f (i+2) = w ≫ J.cocomplex.d _ _ + _
    erw [(hs (i+1)).comp_descToInjective _ hz,add_sub_cancel]

include h₀ h in
theorem same_map (he : a ≫ φ.f 0 = a ≫ ψ.f 0) (F : C ⥤ D) [F.Additive] (q : ℕ) :
    homologyMap (appliedMap F φ) q = homologyMap (appliedMap F ψ) q :=
  (F.mapHomotopy (homotopy h₀ h J φ ψ he).some).homologyMap_eq q

end ANNS.ChapterII.DerivedAcross
