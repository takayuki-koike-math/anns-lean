module

public import ANNS.ChapterII.HomExtExtensions
public import ANNS.ChapterII.HomExtNatural
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-! # ANNS II.3.47, II.3.61, II.3.108. Testing projectivity and the existence of a prescribed morphism of extensions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.HomExt

open Modules InternalHom SheafModules
open OrderedCech OrderedCech.Comparison CategoryTheory.Abelian
attribute [local instance] ANNS.ChapterII.sections_additive has_ext enough
universe u
variable {X : RingedSpace.{u}} {L M N P : Modules.Mod X}
    {C : ShortComplex (Modules.Mod X)} {n : ℕ} (hm : FiniteLocallyFree M)

open SplittingClass
variable {T : ShortComplex (Modules.Mod X)} (h : C.ShortExact) (k : T.ShortExact)
    (hq : FiniteLocallyFree C.X₃) (ht : FiniteLocallyFree T.X₃)

theorem morphism_iff (f : C.X₁ ⟶ T.X₁) (g : C.X₃ ⟶ T.X₃) :
    (Underlying.D (ring X) 1).map (post C.X₃ f) (classOf h hq) =
      (Underlying.D (ring X) 1).map (pre g T.X₁) (classOf k ht) ↔
    ∃ b : C.X₂ ⟶ T.X₂, f ≫ T.f = C.f ≫ b ∧ b ≫ T.g = C.g ≫ g := by
  rw [← derived_extClass,← derived_extClass,← derived_post,← derived_pre ht hq,
    (derived hq T.X₁ 1).injective.eq_iff]
  exact YonedaExtension.morphism_iff h k f g

include hm

theorem projective_iff :
    Projective M ↔ ∀ N : Modules.Mod X, Subsingleton (SplittingClass.H M N) := by
  constructor
  · intro _ N
    apply (split_all_iff hm).mp
    exact fun E ↦ ⟨E.short.splittingOfProjective⟩
  · intro hz
    constructor
    intro A B f q he
    let S := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
    have hs : S.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_kernel q)
    exact (lift_iff hs hm f).mp ((hz S.X₁).elim _ _)

theorem higher [Projective M] (N : Modules.Mod X) (n : ℕ) :
    Subsingleton ((Underlying.D (ring X) (n+1)).obj (homSheaf M N)) := by
  have := Ext.subsingleton_of_projective M N n
  exact (derived hm N (n+1)).surjective.subsingleton

theorem projective_iff_all :
    Projective M ↔ ∀ (N : Modules.Mod X) (n : ℕ),
      Subsingleton ((Underlying.D (ring X) (n+1)).obj (homSheaf M N)) :=
  ⟨fun _ N n ↦ higher hm N n,fun hz ↦ (projective_iff hm).mpr (fun N ↦ hz N 0)⟩

end ANNS.ChapterII.Ringed.HomExt
