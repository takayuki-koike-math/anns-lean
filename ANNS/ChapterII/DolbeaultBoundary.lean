module

public import ANNS.ChapterII.PlaneDolbeaultQuotient
public import ANNS.ChapterII.UnderlyingZero

/-! # ANNS Exercise II.1. The quotient in ordinary sheaf cohomology and its boundary formula on smooth forms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 490000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.PlaneDolbeault

open FunctionRegularity SheafModules OrderedCech OrderedCech.Comparison
open scoped ContDiff Manifold
attribute [local instance] has_ext sections_additive
variable (Ω : Opens ℂ)

abbrev kernelSheaf := (Underlying.forgetAb (scalars Ω).sheaf).obj (O Ω)

def exercise_II_1_iii_ext : Hs (kernelSheaf Ω) 1 ≃+ quotient Ω :=
  (Underlying.compare (O Ω) 1).symm.trans (exercise_II_1_iii Ω).toAddEquiv

def formZero (g : (globals Ω).obj (A Ω)) :
    Hs ((Underlying.forgetAb (scalars Ω).sheaf).obj (A Ω)) 0 :=
  (Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens (TopCat.of Ω)))).symm g

theorem inverse_ext (g : (globals Ω).obj (A Ω)) :
    (exercise_II_1_iii_ext Ω).symm (Submodule.Quotient.mk g) =
      connectingS (exercise_II_1_ii Ω) 0 (formZero Ω g) := by
  change Underlying.compare (O Ω) 1 ((exercise_II_1_iii Ω).symm (Submodule.Quotient.mk g)) = _
  rw [inverse_mk]
  exact Underlying.compare_connectingZero (shortExact Ω) g

theorem acyclic_ext (n : ℕ) :
    Subsingleton (Hs ((Underlying.forgetAb (scalars Ω).sheaf).obj (A Ω)) (n+1)) :=
  Underlying.acyclic (A Ω) (acyclic Ω) n

theorem kernel_higher (n : ℕ) : Subsingleton (Hs (kernelSheaf Ω) (n+2)) := by
  have hz := acyclic_ext Ω n
  have hz' := acyclic_ext Ω (n+1)
  have zero (x : Hs (kernelSheaf Ω) (n+2)) : x = 0 := by
    obtain ⟨a,rfl⟩ := Sheaf.H.longSequence_exact₁ (exercise_II_1_ii Ω) x
      (hz'.elim _ _) (show n+1+1 = n+2 from rfl)
    rw [hz.elim a 0,map_zero]
  exact ⟨fun x y ↦ (zero x).trans (zero y).symm⟩

end ANNS.ChapterII.PlaneDolbeault
