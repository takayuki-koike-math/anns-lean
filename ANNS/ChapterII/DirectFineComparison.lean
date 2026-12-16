module

public import ANNS.ChapterII.DirectFineRestriction

/-! # ANNS II.3.102. Computing cohomology on open subspaces -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.Modules

universe u
open SheafModules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {X : RingedSpace.{u}} (W : Opens X)

abbrev onSections := SheafOfModules.evaluation.{u} (onRing W) (op ⊤)

instance onSections_additive : (onSections W).Additive := by
  unfold onSections SheafOfModules.evaluation
  infer_instance

theorem ambient_top : (ambient W).obj ⊤ = W := by
  ext x
  constructor
  · rintro ⟨y,_,rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x,hx⟩,trivial,rfl⟩

variable {A : Mod X} (I : InjectiveResolution A)

theorem restricted_acyclic :
    IsAcyclicResolution (onSections W)
      (((onOpen W).mapHomologicalComplex _).obj I.cocomplex)
      ((onOpen W).map (I.ι.f 0)) where
  mono := (onOpen W).map_mono _
  first := ⟨by
    change (onOpen W).map _ ≫ (onOpen W).map _ = 0
    rw [← (onOpen W).map_comp,I.ι_f_zero_comp_complex_d,(onOpen W).map_zero],
    I.exact₀.map (onOpen W)⟩
  exact n := ShortComplex.Exact.map (I.cocomplex_exactAt_succ n) (onOpen W)
  acyclic n := flabby_acyclic (X := TopCat.of W) (onRing W) ⊤
    (onOpen_flabby W (injective_isFlabby (ring X) (I.cocomplex.X n)))

/-- Both sides are modules over precisely the same ring of sections.
Here `(ambient W).obj ⊤ = W` by `ambient_top`. -/
def cohomology_on_open (n : ℕ) :
    (sheafCohomology X (ring X) ((ambient W).obj ⊤) n).obj A ≅
      (sheafCohomology (TopCat.of W) (onRing W) ⊤ n).obj ((onOpen W).obj A) :=
  definition_3_46_resolution (sections X ((ambient W).obj ⊤)) I n ≪≫
    (proposition_3_49 (onSections W) (restricted_acyclic W I) n).symm

def fineOn (A : Mod X) : Prop :=
  IsFine (X := TopCat.of W) (onRing W) ((onOpen W).obj A)

theorem fineOn_acyclic [T2Space W] [ParacompactSpace W] (ha : fineOn W A) :
    definition_3_48 (sections X W) A := by
  have h : definition_3_48 (sections X ((ambient W).obj ⊤)) A :=
    fun q hq ↦ ((proposition_3_63_iii (X := TopCat.of W) (onRing W) _ ha).2 q hq).of_iso
      (cohomology_on_open W (injectiveResolution A) q)
  rwa [ambient_top] at h

end ANNS.ChapterII.Ringed.Modules
