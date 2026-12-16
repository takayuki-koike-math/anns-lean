module

public import ANNS.ChapterII.RingedTwistFlat
public import Mathlib.RingTheory.Flat.CategoryTheory
public import ANNS.ChapterII.SheafModuleStalkExactness

/-! # II.3.105. Local exactness after sheafification -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Descent
open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
universe u
variable {X : RingedSpace.{u}}

open Modules
variable {M : Modules.Mod X} {U V W T D : Opens X}
variable {N : Modules.Mod X} {ι : Type u} {P : ι → Opens X}

open Descent.Frame

namespace Twist
open MonoidalCategory
open scoped TensorProduct

variable {A B : pre X}

variable (L : Modules.Mod X ⥤ pre X)

abbrev evaluation (X : RingedSpace.{u}) (U : Opens X) :=
  PresheafOfModules.evaluation.{u} (ring X).obj (op U)

theorem post_eval {D : Type} [SmallCategory D] [FinCategory D]
    (F : D ⥤ Modules.Mod X) (U : Opens X) [PreservesFiniteLimits (L ⋙ evaluation X U)] :
    Function.Bijective ((limit.post F L).app (op U)) := by
  let G := evaluation X U
  have h : IsIso (G.map (limit.post F L) ≫ limit.post (F ⋙ L) G) := by
    rw [limit.post_post]
    infer_instance
  have : IsIso (G.map (limit.post F L)) := IsIso.of_isIso_comp_right _ (limit.post (F ⋙ L) G)
  exact (ConcreteCategory.isIso_iff_bijective (G.map (limit.post F L))).mp this

theorem local_exact_left (hp : iSup P = ⊤)
    (h : ∀ i (U : Opens X), U ≤ P i → PreservesFiniteLimits (L ⋙ evaluation X U)) :
    PreservesFiniteLimits (L ⋙ sheafify X) := by
  constructor
  intro D _ _
  constructor
  intro F
  have : IsIso ((sheafify X).map (limit.post F L)) :=
    local_iso _ hp (fun i U k ↦ by
      have := h i U k
      exact post_eval L F U)
  have : IsIso (limit.post F (L ⋙ sheafify X)) := by
    rw [← limit.post_post]
    infer_instance
  exact preservesLimit_of_isIso_post _ F

abbrev before (M : Modules.Mod X) :=
  underlying X ⋙ tensorRight (base M)

theorem left_of_flat_sections (E : Modules.Mod X) (hp : iSup P = ⊤)
    (h : ∀ i (U : Opens X), U ≤ P i → Module.Flat (R X U) (sec E U)) :
    PreservesFiniteLimits (Modules.tensor E) := by
  apply local_exact_left (before E) hp
  intro i U hu
  have := h i U hu
  let G : Modules.Mod X ⥤ ModuleCat.{u} (R X U) := SheafOfModules.evaluation (ring X) (op U)
  let : PreservesFiniteLimits G := inferInstanceAs
    (PreservesFiniteLimits (SheafOfModules.evaluation.{u} (ring X) (op U)))
  exact inferInstanceAs (PreservesFiniteLimits
    (G ⋙ tensorRight
      (show ModuleCat (R X U) from E.val.obj (op U))))

end Twist
end Descent
end ANNS.ChapterII.Ringed
