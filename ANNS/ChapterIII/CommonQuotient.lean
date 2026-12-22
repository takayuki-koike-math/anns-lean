module

public import ANNS.ChapterIII.FiniteFibreQuotient

/-! # ANNS III.2.110. Equivalent quotients by the same null space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open Set Function Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace ANNS.ChapterIII.L2Existence


variable {E F Z : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup Z] [Module ℂ Z]
    (s : E →ₗ[ℂ] F) (t : E →ₗ[ℂ] Z)

def quotientMap (hs : Surjective s) (ht : s.ker ≤ t.ker) : F →ₗ[ℂ] Z :=
  LinearMap.liftOfSurjective hs ⟨t,ht⟩

theorem quotientMap_apply (hs : Surjective s) (ht : s.ker ≤ t.ker) (x : E) :
    quotientMap s t hs ht (s x) = t x :=
  LinearMap.equivOfSurjective_apply hs ht

def quotientEquiv (hs : Surjective s) (ht : Surjective t) (he : s.ker = t.ker) :
    F ≃ₗ[ℂ] Z :=
  LinearEquiv.ofLinearMap (quotientMap s t hs he.le) (quotientMap t s ht he.ge)
    (by
      ext z
      obtain ⟨x,rfl⟩ := ht z
      rw [LinearMap.comp_apply,quotientMap_apply,quotientMap_apply,LinearMap.id_apply])
    (by
      ext y
      obtain ⟨x,rfl⟩ := hs y
      rw [LinearMap.comp_apply,quotientMap_apply,quotientMap_apply,LinearMap.id_apply])

theorem exists_quotientMap (hs : Surjective s) (ht : s.ker ≤ t.ker) :
    ∃ T : F →ₗ[ℂ] Z,∀ x,T (s x) = t x :=
  ⟨quotientMap s t hs ht,quotientMap_apply s t hs ht⟩

end ANNS.ChapterIII.L2Existence
