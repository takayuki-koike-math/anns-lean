module

public import ANNS.ChapterII.CechLeraySummands

/-! # ANNS Exercise II.3. Surjectivity and comparison on the finer cover. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison

universe u
attribute [local instance] has_ext
variable {X : TopCat.{u}} {ι κ τ : Type u} {F : AbSheaf X}
    {U : ι → Opens X} {V : κ → Opens X} {W : τ → Opens X} {q : ℕ}

/-- With a Leray source all derived classes occur on the target of any refinement. -/
theorem kappa_surjective_of_leray (r : Refinement U V) (hl : Leray F U)
    (hv : iSup V = ⊤) (q : ℕ) : Function.Surjective (kappa F q hv) := by
  intro y
  obtain ⟨x,rfl⟩ := (leray_bijective hl q).2 y
  exact ⟨onH F.obj r q x,kappa_refine r hl.1 hv x⟩

theorem refinement_surjective_iff (r : Refinement U V) (hl : Leray F U)
    (hv : iSup V = ⊤) (q : ℕ) :
    Function.Surjective (pullH F.obj q r) ↔ Function.Injective (kappa F q hv) := by
  constructor
  · intro h x y e
    obtain ⟨a,rfl⟩ := h x
    obtain ⟨b,rfl⟩ := h y
    change kappa F q hv (onH F.obj r q a) = kappa F q hv (onH F.obj r q b) at e
    rw [kappa_refine r hl.1 hv,kappa_refine r hl.1 hv] at e
    exact congrArg _ ((leray_bijective hl q).1 e)
  · intro h y
    obtain ⟨x,hx⟩ := (leray_bijective hl q).2 (kappa F q hv y)
    exact ⟨x,h ((kappa_refine r hl.1 hv x).trans hx)⟩

theorem refinement_bijective_one (r : Refinement U V) (hl : Leray F U)
    (hv : iSup V = ⊤) : Function.Bijective (pullH F.obj 1 r) :=
  ⟨exercise_II_3_i F r hv,(refinement_surjective_iff r hl hv 1).mpr (degree_one_inj F hv)⟩

/-- In particular, the coarse cover of any degree-one counterexample cannot be Leray. -/
theorem not_leray_of_failure (r : Refinement U V) (hv : iSup V = ⊤)
    (h : ¬Function.Surjective (pullH F.obj 1 r)) : ¬Leray F U :=
  fun hl ↦ h (refinement_bijective_one r hl hv).2

theorem refinement_bijective_iff [T2Space X] [ParacompactSpace X] (r : Refinement U V)
    (hl : Leray F U) (hv : iSup V = ⊤) (q : ℕ) :
    Function.Bijective (pullH F.obj q r) ↔ AllRefinements F q V := by
  rw [← kappa_injective_iff F q hv,← refinement_surjective_iff r hl hv]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨exercise_II_3_v r hl hv q,h⟩⟩

end ANNS.ChapterII.OrderedCech.Comparison
