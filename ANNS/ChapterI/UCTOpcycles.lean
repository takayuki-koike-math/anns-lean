module

public import ANNS.ChapterI.DualHomologyExt
public import ANNS.ChapterI.ChainCohomology

/-! # The exact sequence from homology to the cokernel of the incoming differential
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct
universe u v w

namespace ANNS.UniversalCoefficients

variable {R : Type u} [CommRing R] (S : ShortComplex (ModuleCat.{u} R))

open DualHomology

abbrev Q := ModuleCat.of R (S.X₂ ⧸ S.f.hom.range)

theorem sq : S.g.hom.comp S.f.hom = 0 := ModuleCat.hom_ext_iff.mp S.zero

def fromHomology : Homology S.f.hom S.g.hom (sq S) →ₗ[R] Q S :=
  (toCycles S.f.hom S.g.hom (sq S)).range.liftQ
    (S.f.hom.range.mkQ.comp S.g.hom.ker.subtype) (by
      rintro _ ⟨x,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩)

theorem fromHomology_injective : Injective (fromHomology S) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨z,rfl⟩ := (toCycles S.f.hom S.g.hom (sq S)).range.mkQ_surjective z
  obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero S.f.hom.range).mp
    (show S.f.hom.range.mkQ z.val = 0 from hz)
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,Subtype.ext hx⟩

def toBoundaries : Q S →ₗ[R] S.g.hom.range :=
  S.f.hom.range.liftQ S.g.hom.rangeRestrict (by
    rintro _ ⟨x,rfl⟩
    exact Subtype.ext (show S.g.hom (S.f.hom x) = 0 from congr($(sq S) x)))

def opcycleSequence : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (S.moduleCatHomologyIso.hom ≫ ModuleCat.ofHom (fromHomology S))
    (ModuleCat.ofHom (toBoundaries S)) (by
      rw [Category.assoc, show ModuleCat.ofHom (fromHomology S) ≫ ModuleCat.ofHom
        (toBoundaries S) = 0 by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro z
          obtain ⟨z,rfl⟩ := (toCycles S.f.hom S.g.hom (sq S)).range.mkQ_surjective z
          exact Subtype.ext z.property, Limits.comp_zero])

theorem opcycleSequence_exact : (opcycleSequence S).ShortExact where
  mono_f := by
    let : Mono (ModuleCat.ofHom (fromHomology S)) :=
      (ModuleCat.mono_iff_injective _).mpr (fromHomology_injective S)
    exact inferInstanceAs (Mono (S.moduleCatHomologyIso.hom ≫ ModuleCat.ofHom (fromHomology S)))
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (by
    rintro ⟨_,x,rfl⟩
    exact ⟨S.f.hom.range.mkQ x,rfl⟩)
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro z hz
    obtain ⟨x,rfl⟩ := S.f.hom.range.mkQ_surjective z
    have hx : S.g.hom x = 0 := congrArg Subtype.val (show S.g.hom.rangeRestrict x = 0 from hz)
    let y : Homology S.f.hom S.g.hom (sq S) := Submodule.Quotient.mk (⟨x,hx⟩ : S.g.hom.ker)
    obtain ⟨t,ht⟩ := S.moduleCatHomologyIso.toLinearEquiv.surjective y
    refine ⟨t,?_⟩
    change fromHomology S (S.moduleCatHomologyIso.toLinearEquiv t) = _
    rw [ht]
    rfl

end ANNS.UniversalCoefficients
