module

public import ANNS.ChapterII.DerivedAcrossComparison

/-! # ANNS II.3.49, II.3.69. Canonical computation on arbitrary acyclic resolutions on both sides. -/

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

variable (A : C ⥤ B) [A.Additive] [PreservesFiniteLimits A] [PreservesFiniteColimits A]
    {F : C ⥤ D} [F.Additive] {G : B ⥤ D} [G.Additive]
    (α : F ⟶ A ⋙ G) {X Y : C} {Z W : B}
    {K L : CochainComplex C ℕ} {T U : CochainComplex B ℕ}
    {a : X ⟶ K.X 0} {b : Y ⟶ L.X 0} {c : Z ⟶ T.X 0}

variable [EnoughInjectives C] [EnoughInjectives B]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    (h : IsAcyclicResolution F K a) (k : IsAcyclicResolution G T c)

theorem canonical_map (f : A.obj X ⟶ Z) (φ : applied A K ⟶ T)
    (hφ : A.map a ≫ φ.f 0 = f ≫ c) (q : ℕ) :
    (derived A α q).app X ≫ (G.rightDerived q).map f ≫ (canonical G k q).hom =
      (canonical F h q).hom ≫ homologyMap (link A α φ) q := by
  let J := injectiveResolution Z
  obtain ⟨ψ,hψ⟩ := lift_resolution k.mono k.first k.exact J
  have he : A.map a ≫ (φ ≫ ψ).f 0 = A.map (𝟙 X) ≫ f ≫ J.ι.f 0 := by
    rw [HomologicalComplex.comp_f,A.map_id,Category.id_comp,← Category.assoc,hφ,Category.assoc,hψ]
  have e := compare A α h (𝟙 X) f J _ he q
  rw [CategoryTheory.Functor.map_id,Category.id_comp] at e
  have : QuasiIso (appliedMap G ψ) := resolution_isQuasiIso G k J ψ hψ
  rw [← cancel_mono (homologyMap (appliedMap G ψ) q),Category.assoc,Category.assoc,
    canonical_lift G k J ψ hψ,Category.assoc,← homologyMap_comp]
  exact e.trans (congrArg (fun v ↦ (canonical F h q).hom ≫ homologyMap v q) (by
    unfold link appliedMap
    rw [CategoryTheory.Functor.map_comp,Category.assoc]))

end ANNS.ChapterII.DerivedAcross
