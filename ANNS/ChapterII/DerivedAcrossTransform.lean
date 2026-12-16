module

public import ANNS.ChapterII.DerivedAcrossHomotopy
public import ANNS.ChapterII.DerivedSquareZero

/-! # ANNS II.3.49, II.3.69. Derive a natural transformation to a composite with an exact functor. -/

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

omit [PreservesFiniteLimits A] [PreservesFiniteColimits A] in
abbrev link (φ : applied A K ⟶ T) : applied F K ⟶ applied G T :=
  DerivedChange.cochain α K ≫ appliedMap G φ

omit [PreservesFiniteLimits A] [PreservesFiniteColimits A] in
theorem link_natural (φ : K ⟶ L) (ψ : applied A L ⟶ T) (θ : T ⟶ U) :
    appliedMap F φ ≫ link A α ψ ≫ appliedMap G θ =
      link A α (appliedMap A φ ≫ ψ ≫ θ) := by
  ext i
  change F.map (φ.f i) ≫ (α.app (L.X i) ≫ G.map (ψ.f i)) ≫ G.map (θ.f i) =
    α.app (K.X i) ≫ G.map (A.map (φ.f i) ≫ ψ.f i ≫ θ.f i)
  rw [Category.assoc,← Category.assoc,α.naturality,G.map_comp,G.map_comp,Category.assoc]
  rfl

variable [EnoughInjectives C] [EnoughInjectives B]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    (h : IsAcyclicResolution F K a) (k : IsAcyclicResolution G T c)

omit [PreservesFiniteLimits F] [EnoughInjectives B] in
include h in
theorem lift (J : InjectiveResolution (A.obj X)) :
    ∃ φ : applied A K ⟶ J.cocomplex, A.map a ≫ φ.f 0 = J.ι.f 0 := by
  have := h.mono
  obtain ⟨_,h₀⟩ := h.first
  exact lift_resolution (K := applied A K) (A.map_mono a) ⟨_,h₀.map A⟩
    (fun i ↦ ShortComplex.Exact.map (h.exact i) A) J

omit [PreservesFiniteLimits F] [PreservesFiniteLimits G] [EnoughInjectives B] in
include h in
theorem link_unique (J : InjectiveResolution Z) (φ ψ : applied A K ⟶ J.cocomplex)
    (e : A.map a ≫ φ.f 0 = A.map a ≫ ψ.f 0) (q : ℕ) :
    homologyMap (link A α φ) q = homologyMap (link A α ψ) q := by
  obtain ⟨_,h₀⟩ := h.first
  have he := same_map (K := applied A K) (a := A.map a) ⟨_,h₀.map A⟩
    (fun i ↦ ShortComplex.Exact.map (h.exact i) A) J φ ψ e G q
  rw [link,link,homologyMap_comp,homologyMap_comp,he]

def component (X : C) (q : ℕ) :
    (F.rightDerived q).obj X ⟶ (G.rightDerived q).obj (A.obj X) :=
  let I := injectiveResolution X
  let J := injectiveResolution (A.obj X)
  (I.isoRightDerivedObj F q).hom ≫
    homologyMap (link A α (lift A (injective_acyclic F I) J).choose) q ≫
      (J.isoRightDerivedObj G q).inv

end ANNS.ChapterII.DerivedAcross
