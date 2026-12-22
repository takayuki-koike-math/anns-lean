module

public import ANNS.ChapterIII.NadelMonoLift
public import ANNS.ChapterIII.CartanCohomology
public import ANNS.ChapterII.UnderlyingZero
public import ANNS.ChapterII.RingedFreeKernel

/-! # ANNS III.2.136. Global lifting and the short exact sequence used in (191) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules HolBundle DefiningIdeal
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true

variable {S : RingedSpace.{0}} {M N : Modules.Mod S} {U T : Opens S}


attribute [local instance] ANNS.ChapterII.sections_additive


theorem lift_of_one {X : TopCat.{0}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{0}}
    {C : ShortComplex (SheafOfModules.{0} R)} (h : C.ShortExact)
    (hz : IsZero ((sheafCohomology X R ⊤ 1).obj C.X₁)) :
    Function.Surjective (C.g.val.app (op ⊤)) := by
  intro t
  let e := sheafCohomology_zero X R ⊤
  let c := (e.app C.X₃).inv t
  have h₀ : Subsingleton ((Underlying.D (X := X) R (0+1)).obj C.X₁) :=
    ModuleCat.isZero_iff_subsingleton.mp hz
  obtain ⟨z,hz⟩ := (Underlying.kernel_iff (X := X) h c).mp (h₀.elim _ _)
  refine ⟨(e.app C.X₂).hom z,?_⟩
  have he := ConcreteCategory.congr_hom (e.hom.naturality C.g) z
  exact he.symm.trans ((congrArg (e.app C.X₃).hom hz).trans
    ((e.app C.X₃).toLinearEquiv.apply_symm_apply t))

abbrev quotientSequence (f : M ⟶ N) :=
  ShortComplex.mk f (cokernel.π f) (cokernel.condition f)

theorem quotient_short (f : M ⟶ N) (hm : Mono f) : (quotientSequence f).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) hm
    (inferInstanceAs (Epi (cokernel.π f)))

theorem onto_quotient (f : M ⟶ N) (hm : Mono f)
    (hz : IsZero ((sheafCohomology S.carrier (ring S) ⊤ 1).obj M)) :
    Function.Surjective ((cokernel.π f).val.app (op ⊤)) :=
  lift_of_one (X := S.carrier) (quotient_short f hm) hz

theorem quotient_zero (f : M ⟶ N) (v : sec M U) :
    (cokernel.π f).val.app (op U) (f.val.app (op U) v) = 0 :=
  congrArg (fun g => g.val.app (op U) v) (cokernel.condition f)

theorem quotient_ker (f : M ⟶ N) (hm : Mono f) (v : sec N U)
    (hv : (cokernel.π f).val.app (op U) v = 0) : ∃ w, f.val.app (op U) w = v :=
  (Twist.on_sections (quotientSequence f) (quotient_short f hm) U).1 v |>.mp hv

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
