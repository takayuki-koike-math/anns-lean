module

public import ANNS.ChapterII.DerivedSquareResolution

/-! # ANNS II.3.49, II.3.74. Canonical derived comparison for an exact change of source and target. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.DerivedSquare

universe c b d e hc hb hd he

open HomologicalComplex ResolutionCycles ResolutionSign
variable {C : Type c} [Category.{hc} C] [Abelian C]
    {B : Type b} [Category.{hb} B] [Abelian B]
    {D : Type d} [Category.{hd} D] [Abelian D]
    {E : Type e} [Category.{he} E] [Abelian E]
variable (A : C ⥤ B) [A.Additive]
    (P : E ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    {F : C ⥤ D} [F.Additive] {G : B ⥤ E} [G.Additive]
    (α : F ≅ A ⋙ G ⋙ P) {K L : CochainComplex C ℕ}

variable [EnoughInjectives C] [EnoughInjectives B]
    [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    {X Y : C} {a : X ⟶ K.X 0} {b : Y ⟶ L.X 0}
    (h : IsAcyclicResolution F K a) (k : IsAcyclicResolution F L b)
    (h' : IsAcyclicResolution G (applied A K) (A.map a))
    (k' : IsAcyclicResolution G (applied A L) (A.map b))

variable [PreservesFiniteLimits A] [PreservesFiniteColimits A]
    (ha : ∀ I : C, Injective I → definition_3_48 G (A.obj I))

omit [PreservesFiniteLimits F] [PreservesFiniteLimits G] in
theorem map_resolution (h : IsAcyclicResolution F K a)
    (hA : ∀ i, definition_3_48 G (A.obj (K.X i))) :
    IsAcyclicResolution G (applied A K) (A.map a) := by
  have := h.mono
  refine ⟨inferInstance,?_,?_,hA⟩
  · obtain ⟨_,h₀⟩ := h.first
    exact ⟨_,h₀.map A⟩
  · intro i
    exact ShortComplex.Exact.map (h.exact i) A

include ha in
omit [PreservesFiniteLimits G] in
theorem onInjective (I : InjectiveResolution X) :
    IsAcyclicResolution G (applied A I.cocomplex) (A.map (I.ι.f 0)) :=
  map_resolution A (injective_acyclic (𝟭 C) I) (fun _ ↦ ha _ inferInstance)

/-- Commute right derived functors with an exact square. -/
def derived (ha : ∀ I : C, Injective I → definition_3_48 G (A.obj I)) (q : ℕ) :
    F.rightDerived q ≅ A ⋙ G.rightDerived q ⋙ P :=
  NatIso.ofComponents (fun X ↦ comparison A P α
    (injective_acyclic F (injectiveResolution X))
    (onInjective A ha (injectiveResolution X)) q)
    (fun {X Y} f ↦ comparison_natural A P α
      (injective_acyclic F (injectiveResolution X)) (injective_acyclic F (injectiveResolution Y))
      (onInjective A ha (injectiveResolution X)) (onInjective A ha (injectiveResolution Y)) f _
      (InjectiveResolution.desc_commutes_zero f (injectiveResolution Y) (injectiveResolution X)) q)

include ha in
theorem derived_eq (q : ℕ) :
    (derived A P α ha q).app X = comparison A P α h h' q := by
  let I := injectiveResolution X
  obtain ⟨φ,hφ⟩ := lift_resolution h.mono h.first h.exact I
  have e := comparison_natural A P α h (injective_acyclic F I) h' (onInjective A ha I)
    (𝟙 X) φ (by simpa using hφ) q
  rw [CategoryTheory.Functor.map_id,Category.id_comp,A.map_id,
    CategoryTheory.Functor.map_id,P.map_id,Category.comp_id] at e
  exact Iso.ext e

end ANNS.ChapterII.DerivedSquare
