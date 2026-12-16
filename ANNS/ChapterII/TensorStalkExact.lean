module

public import ANNS.ChapterII.TensorStalkPoint
public import ANNS.ChapterII.RingedLocalExact
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # ANNS after II.3.104, Stacks 01CB. Exactness can be tested in modules over the actual commutative stalk rings. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.TensorStalk

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates
open MonoidalCategory
open scoped TensorProduct
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X} {M N P Q : Modules.Mod X} {x : X}

theorem exact_iff (C : ShortComplex (Modules.Mod X)) :
    C.Exact ↔ ∀ x : X, Function.Exact (pointMap x C.f) (pointMap x C.g) := by
  rw [SheafModules.exact_iff_stalkFunctor_map_exact]
  exact forall_congr' (fun x ↦ ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
    (C.map (SheafModules.stalkFunctor (ring X) x)))

theorem shortExact_iff (C : ShortComplex (Modules.Mod X)) :
    C.ShortExact ↔ ∀ x : X, Function.Injective (pointMap x C.f) ∧
      Function.Exact (pointMap x C.f) (pointMap x C.g) ∧ Function.Surjective (pointMap x C.g) := by
  refine ⟨fun h x ↦ ⟨(mono_iff C.f).mp h.mono_f x,(exact_iff C).mp h.exact x,
    (epi_iff C.g).mp h.epi_g x⟩,fun h ↦ ?_⟩
  exact ShortComplex.ShortExact.mk' ((exact_iff C).mpr (fun x ↦ (h x).2.1))
    ((mono_iff C.f).mpr (fun x ↦ (h x).1)) ((epi_iff C.g).mpr (fun x ↦ (h x).2.2))

instance point_additive : (point x).Additive where
  map_add := by
    intro M N f g
    apply ConcreteCategory.hom_ext
    intro z
    obtain ⟨U,_,hu,s,rfl⟩ := rep (show x ∈ (⊤ : Opens X) from trivial) (show stalk M x from z)
    change pointMap x (f+g) (germ M hu s) = pointMap x f (germ M hu s) + pointMap x g (germ M hu s)
    rw [pointMap_germ,pointMap_germ,pointMap_germ]
    exact map_add (germ N hu) _ _

theorem point_exact (x : X) : ExactFunctor (point x) := by
  apply (definition_3_38_shortExact _).mpr
  intro C h
  obtain ⟨hi,he,hs⟩ := (shortExact_iff C).mp h x
  exact ShortComplex.ShortExact.mk'
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr he)
    ((ModuleCat.mono_iff_injective _).mpr hi) ((ModuleCat.epi_iff_surjective _).mpr hs)

end ANNS.ChapterII.Ringed.TensorStalk
