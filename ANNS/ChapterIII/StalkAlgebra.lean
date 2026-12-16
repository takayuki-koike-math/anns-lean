module

public import ANNS.ChapterIII.HolomorphicStalk
public import ANNS.ChapterIII.LocalGerms
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! # ANNS III.1.32–34. From germs at zero to the actual sheaf stalk at an arbitrary point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII

open Coherence
open scoped Weierstrass
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Opens E}

/-- The actual RingCat stalk, with its original ring operations. -/
abbrev HolStalk (x : Ω) := ringAt (Holomorphic.sheaf Ω) x

variable [FiniteDimensional ℂ E]

namespace HolStalk

scoped instance commRing (x : Ω) : CommRing (HolStalk x) :=
  { (inferInstance : Ring (HolStalk x)) with
    mul_comm := fun a b ↦ (Holomorphic.stalkEquiv x).injective
      (by rw [map_mul,map_mul,mul_comm]) }

theorem localRing (x : Ω) : IsLocalRing (HolStalk x) :=
  (Holomorphic.stalkEquiv x).symm.isLocalRing

theorem domain (x : Ω) : IsDomain (HolStalk x) :=
  Function.Injective.isDomain (Holomorphic.stalkEquiv x) (Holomorphic.stalkEquiv x).injective

end HolStalk

open scoped HolStalk

theorem theorem_1_32 (x : Ω) : IsNoetherianRing (HolStalk x) := by
  let _ := Weierstrass.theorem_1_32 E
  let e := (Holomorphic.stalkEquiv x).symm
  exact isNoetherianRing_of_surjective _ _ e.toRingHom e.surjective

theorem theorem_1_33 (x : Ω) : UniqueFactorizationMonoid (HolStalk x) :=
  (Holomorphic.stalkEquiv x).symm.toMulEquiv.uniqueFactorizationMonoid
    (Weierstrass.theorem_1_33 E)

/-- Exact product, with neither an extra unit nor an empty list of factors. -/
theorem theorem_1_33_factors {x : Ω} (a : HolStalk x) (ha : a ≠ 0) (hu : ¬ IsUnit a) :
    ∃ f : Multiset (HolStalk x), (∀ b ∈ f, Irreducible b) ∧ f.prod = a ∧ f ≠ ∅ := by
  let _ := theorem_1_33 x
  exact (WfDvdMonoid.not_isUnit_iff_exists_factors_eq a ha).mp hu

theorem theorem_1_33_unique {x : Ω} (f g : Multiset (HolStalk x))
    (hf : ∀ b ∈ f, Irreducible b) (hg : ∀ b ∈ g, Irreducible b)
    (he : f.prod = g.prod) : Multiset.Rel Associated f g := by
  let _ := theorem_1_33 x
  exact UniqueFactorizationMonoid.factors_unique hf hg (he ▸ Associated.refl _)

theorem remark_1_34 {x : Ω} (I : Ideal (HolStalk x)) :
    IsNoetherianRing (HolStalk x ⧸ I) := by
  let _ := theorem_1_32 x
  exact isNoetherianRing_of_surjective _ _ (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

end ANNS.ChapterIII
