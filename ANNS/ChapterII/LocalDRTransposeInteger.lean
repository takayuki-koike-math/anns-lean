module

public import ANNS.ChapterII.LocalDRTransposeIdentify

/-! # ANNS II.3.65, II.3.73. Signed cohomology on nonnegative classes of arbitrary integer complexes. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

universe u
open HomologicalComplex
namespace Transpose

theorem integer_class {K L : CochainComplex (ModuleCat.{u} ℂ) ℤ} (φ : K ⟶ L) (q : ℕ)
    (x : NonnegativeCohomology.cycles (IntegerCochain.d K) q)
    (y : NonnegativeCohomology.cycles (IntegerCochain.d L) q)
    (h : φ.f q x.val = y.val) :
    (homologyMap φ q).hom (IntegerCochain.homologyClass K q x) =
      IntegerCochain.homologyClass L q y :=
  ModuleHomologyRepresentatives.homologyMap_cyclesMk K q (q+1 : ℕ)
    (by simp) L φ x.val x.property y.val y.property h

end Transpose

end ANNS.ChapterII.LocalDeRham
