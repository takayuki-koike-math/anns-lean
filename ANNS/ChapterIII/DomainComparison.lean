module

public import ANNS.ChapterIII.LocalComplexModel

/-! # ANNS III.2.1. Local model sections and the fixed Oka structure sheaf -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

open Oka.AnalyticSheaf Coherence

variable {V : Opens (H n)} {U W : Opens V}

abbrev scalarSheaf (A : Atlas X) : RingSheaf X := A.functions.toFunctionRegularity.sheaf

theorem domain_section_iff (s : W → ℂ) :
    s ∈ (domain V).Ring W ↔ ∃ g : H n → ℂ, AnalyticOnNhd ℂ g (ambientOpen V W) ∧
      ∀ z : W, g z.val.val = s z := by
  rw [mem_iff]
  constructor
  · rintro ⟨f,hf,he⟩
    let u : H n → ℂ := Function.extend (Subtype.val : V → H n) f 0
    have hu (z : V) : u z.val = f z := Subtype.val_injective.extend_apply _ _ _
    refine ⟨u,?_,fun z ↦ (hu _).trans (he z)⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (domain_iff (u := u) (fun z ↦ (hu z).symm)).mp (hf z hz)
  · rintro ⟨g,hg,he⟩
    exact ⟨fun z ↦ g z.val,fun z hz ↦ (domain_iff (u := g) (fun _ ↦ rfl)).mpr
      (hg z.val ⟨z,hz,rfl⟩),he⟩

def fromOka (V : Opens (H n)) (W : Opens V) :
    Coeff (holomorphicSheaf V) W →+* (domain V).Ring W where
  toFun s := ⟨fun z ↦ sectionValue z s,(domain_section_iff _).mpr
    ⟨_,functionOfSection_analytic V W s,functionOfSection_value V W s⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem fromOka_bijective (V : Opens (H n)) (W : Opens V) :
    Function.Bijective (fromOka V W) := by
  refine ⟨fun s t he ↦ section_ext_value s t fun z ↦ congrArg (fun f : (domain V).Ring W ↦
    f.val z) he,?_⟩
  intro t
  obtain ⟨g,hg,he⟩ := (domain_section_iff _).mp t.property
  exact ⟨sectionOfAnalytic V W g hg,Subtype.ext (funext he)⟩

def domainSections (V : Opens (H n)) (W : Opens V) :
    Coeff (holomorphicSheaf V) W ≃+* (domain V).Ring W :=
  RingEquiv.ofBijective _ (fromOka_bijective V W)

theorem domainSections_apply (s : Coeff (holomorphicSheaf V) W) (p : W) :
    (domainSections V W s).val p = sectionValue p s := rfl

theorem domainSections_restrict (s : Coeff (holomorphicSheaf V) W) (i : U ⟶ W) :
    domainSections V U ((holomorphicSheaf V).obj.map i.op s) =
      (domain V).functions.restrict i (domainSections V W s) := rfl

def modelMap (V : Opens (H n)) : holomorphicSheaf V ⟶ (domain V).scalarSheaf :=
  ⟨{app := fun W ↦ RingCat.ofHom (fromOka V W.unop)
    naturality := fun _ _ _ ↦ rfl}⟩

def modelIso (V : Opens (H n)) : holomorphicSheaf V ≅ (domain V).scalarSheaf := by
  have h (W) : IsIso ((modelMap V).hom.app W) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (fromOka_bijective V W.unop)
  have : IsIso ((CategoryTheory.sheafToPresheaf _ _).map (modelMap V)) :=
    NatIso.isIso_of_isIso_app (modelMap V).hom
  have : IsIso (modelMap V) := isIso_of_reflects_iso _ (CategoryTheory.sheafToPresheaf _ _)
  exact asIso (modelMap V)

end Atlas

end ANNS.ChapterIII.ComplexGeometry
