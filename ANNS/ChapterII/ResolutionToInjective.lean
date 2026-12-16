module

public import ANNS.ChapterII.AcyclicNaturality

/-! # ANNS II.3.74. Comparing an arbitrary exact resolution to an injective one -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w z

open HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {A : C}
    {K : CochainComplex C ℕ} {a : A ⟶ K.X 0}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- As in mathlib's InjectiveResolution.desc, only the target requires injectivity. -/
theorem lift_resolution (hm : Mono a) (h₀ : ExactPair a (K.d 0 1))
    (h : ∀ i, K.ExactAt (i+1)) (I : InjectiveResolution A) :
    ∃ φ : K ⟶ I.cocomplex, a ≫ φ.f 0 = I.ι.f 0 := by
  let b := Injective.factorThru (I.ι.f 0) a
  have hb : a ≫ b = I.ι.f 0 := Injective.comp_factorThru _ _
  obtain ⟨w,hw⟩ := h₀
  have he : a ≫ b ≫ I.cocomplex.d 0 1 = 0 := by
    rw [← Category.assoc,hb]
    exact I.ι_f_zero_comp_complex_d
  let c := hw.descToInjective _ he
  have hc : b ≫ I.cocomplex.d 0 1 = K.d 0 1 ≫ c := (hw.comp_descToInjective _ he).symm
  refine ⟨CochainComplex.mkHom K I.cocomplex b c hc ?_,hb⟩
  rintro n ⟨g,g',e⟩
  have hs := (K.exactAt_iff' n (n+1) (n+2) (by simp) (by simp)).mp (h n)
  have hz : K.d n (n+1) ≫ g' ≫ I.cocomplex.d (n+1) (n+2) = 0 := by
    rw [← Category.assoc,← e,Category.assoc,d_comp_d,comp_zero]
  exact ⟨hs.descToInjective _ hz,(hs.comp_descToInjective _ hz).symm⟩

variable [EnoughInjectives C] {D : Type w} [Category.{z} D] [Abelian D]
    (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T]

theorem resolution_isQuasiIso (h : IsAcyclicResolution T K a)
    (I : InjectiveResolution A) (φ : K ⟶ I.cocomplex) (he : a ≫ φ.f 0 = I.ι.f 0) :
    QuasiIso ((T.mapHomologicalComplex _).map φ) := by
  have hI : IsAcyclicResolution T I.cocomplex (I.ι.f 0) := by
    refine ⟨inferInstance,⟨_,I.exact₀⟩,?_,fun n ↦ definition_3_48_injective T _⟩
    exact fun i ↦ (I.cocomplex.exactAt_iff' i (i+1) (i+2) (by simp) (by simp)).mpr (I.exact_succ i)
  constructor
  intro n
  apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
  have e := proposition_3_49_naturality T h hI φ (𝟙 A) (by simpa using he) n
  rw [CategoryTheory.Functor.map_id,Category.id_comp] at e
  have hi : IsIso ((proposition_3_49 T h n).hom ≫ homologyMap ((T.mapHomologicalComplex _).map φ) n) :=
    e ▸ (by infer_instance : IsIso (proposition_3_49 T hI n).hom)
  exact IsIso.of_isIso_comp_left (proposition_3_49 T h n).hom _

end ANNS.ChapterII
