module

public import ANNS.ChapterIII.ManifoldAnalyticSet
public import ANNS.ChapterIII.UnitStalk
public import ANNS.ChapterIII.ModelStalk

/-! # ANNS III.2.18. The actual vanishing stalk embedded in the local ring. -/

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

variable {U V W : Opens X} {S : Set X}

open Coherence ANNS.ChapterII.SheafModules

def idealInclusion (A : Atlas X) (S : Set X) (x : X) :
    fiber (A.vanish S) x →ₗ[ringAt A.scalarSheaf x] ringAt A.scalarSheaf x :=
  (unitStalk A.scalarSheaf x).symm.toLinearMap.comp
    (stalkMap (X := TopCat.of X) A.scalarSheaf x (A.ideal S).ι).hom

theorem idealInclusion_injective (A : Atlas X) (S : Set X) (x : X) :
    Function.Injective (A.idealInclusion S x) :=
  (unitStalk A.scalarSheaf x).symm.injective.comp
    ((mono_iff_injective_stalkMap (X := TopCat.of X) (A.ideal S).ι).mp inferInstance x)

theorem idealInclusion_germ (hx : x ∈ U) (s : Sec (A.vanish S) U) :
    A.idealInclusion S x (germ (A.vanish S) hx s) = germR A.scalarSheaf hx s.val :=
  (congrArg (unitStalk A.scalarSheaf x).symm
    (stalkMap_germ (X := TopCat.of X) A.scalarSheaf x (A.ideal S).ι U hx s)).trans
      (unitStalk_germ hx _)

def idealStalk (A : Atlas X) (S : Set X) (x : X) :
    Ideal (LocalRing A.object x) :=
  Ideal.comap (forgetStalk A.object x).toRingHom (LinearMap.range (A.idealInclusion S x))

theorem mem_idealStalk (z : LocalRing A.object x) :
    z ∈ A.idealStalk S x ↔ ∃ (U : Opens X) (hx : x ∈ U) (s : A.Ring U),
      (∀ y : U, y.val ∈ S → s.val y = 0) ∧ A.object.space.presheaf.germ U x hx s = z := by
  change (forgetStalk A.object x) z ∈ LinearMap.range (A.idealInclusion S x) ↔ _
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨U,_,h,s,rfl⟩ := smaller (show x ∈ (⊤ : Opens X) from trivial) w
    refine ⟨U,h,s.val,s.property,(forgetStalk A.object x).injective ?_⟩
    rw [forgetStalk_germ,← hw,idealInclusion_germ]
    rfl
  · rintro ⟨U,h,s,hs,rfl⟩
    rw [forgetStalk_germ]
    exact ⟨germ (A.vanish S) h ⟨s,hs⟩,idealInclusion_germ h _⟩


end Atlas

end ANNS.ChapterIII.ComplexGeometry
