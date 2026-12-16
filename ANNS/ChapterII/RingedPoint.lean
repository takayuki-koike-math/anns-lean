module

public import ANNS.ChapterII.RingedValues
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! # II.3.96. The one-point space over ℂ is terminal

We realize it by the actual spectrum of ℂ. The adjunction for locally ringed
spaces applies to every object in ANNS, with no scheme hypothesis on the source.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed

namespace LocRingSpC

abbrev spectrum : LocallyRingedSpace.{0} :=
  Spec.toLocallyRingedSpace.obj (op (CommRingCat.of ℂ))

theorem one_point : Nonempty spectrum ∧ Subsingleton spectrum :=
  ⟨inferInstanceAs (Nonempty (PrimeSpectrum ℂ)),inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))⟩

theorem global_sections : Function.Bijective (toSpecΓ (CommRingCat.of ℂ)) :=
  (ConcreteCategory.isIso_iff_bijective _).mp inferInstance

theorem germ_onto (x : spectrum) : Function.Surjective
    (spectrum.presheaf.germ ⊤ x (show x ∈ (⊤ : Opens spectrum) from trivial)) := by
  intro a
  obtain ⟨V,hx,s,rfl⟩ := spectrum.presheaf.exists_germ_eq a
  have hV : V = ⊤ := top_unique fun y _ ↦ (one_point.2.elim x y) ▸ hx
  subst V
  exact ⟨s,rfl⟩

def point : LocRingSpC where
  space := spectrum
  scalar := (toSpecΓ (CommRingCat.of ℂ)).hom
  residue_surj x := (spectrum.residue_surjective x).comp
    ((germ_onto x).comp global_sections.2)

variable (X : LocRingSpC)

def adj := ΓSpec.locallyRingedSpaceAdjunction.homEquiv X.space (op (CommRingCat.of ℂ))

theorem compatible_point (f : X.space ⟶ point.space) : Compatible X point f ↔
    (adj X).symm f = (CommRingCat.ofHom X.scalar).op := by
  unfold adj
  rw [Adjunction.homEquiv_counit]
  change Compatible X point f ↔
    ((toSpecΓ (CommRingCat.of ℂ)) ≫ f.c.app (op ⊤)).op = (CommRingCat.ofHom X.scalar).op
  constructor
  · intro h
    apply congrArg Quiver.Hom.op
    ext z
    exact h z
  · intro h z
    exact ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop h) z

def toPoint : X ⟶ point :=
  ⟨adj X (CommRingCat.ofHom X.scalar).op,
    (compatible_point X _).mpr ((adj X).symm_apply_apply _)⟩

theorem toPoint_unique (f : X ⟶ point) : f = toPoint X := by
  apply Subtype.ext
  apply (adj X).symm.injective
  exact ((compatible_point X _).mp f.property).trans ((adj X).symm_apply_apply _).symm

def remark_3_96 : IsTerminal point :=
  IsTerminal.ofUniqueHom toPoint toPoint_unique

end LocRingSpC
end ANNS.ChapterII.Ringed
