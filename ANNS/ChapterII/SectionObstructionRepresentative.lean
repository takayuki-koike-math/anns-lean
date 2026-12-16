module

public import ANNS.ChapterII.SectionObstructionClass
public import ANNS.ChapterII.CechFirstGlobal
public import ANNS.ChapterII.CechLerayComparison

/-! # ANNS II.3.61, II.3.80, II.3.108. Measure the difference of local lifts on an arbitrary cover. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.Obstruction

universe u
open OrderedCech OrderedCech.Comparison Underlying
attribute [local instance] has_ext enough ANNS.ChapterII.sections_additive
variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {L M N : SheafOfModules.{u} R} {C T : ShortComplex (SheafOfModules.{u} R)}
    (h : C.ShortExact) {ι : Type u} {U : ι → Opens X}

abbrev ab (M : SheafOfModules.{u} R) := (forgetAb R).obj M
abbrev cochains (M : SheafOfModules.{u} R) (U : ι → Opens X) (n : ℕ) := A (ab M) U n

/-- Local lifts and their signed differences in the kernel, in the order of II.3.75. -/
structure Representative (C : ShortComplex (SheafOfModules.{u} R)) (s : Γ C.X₃)
    (U : ι → Opens X) where
  lift : cochains C.X₂ U 0
  lifts : cm U ((forgetAb R).map C.g) 0 lift = augmentation (ab C.X₃) U s
  gap : cochains C.X₁ U 1
  closed : d (ab C.X₁) U 1 gap = 0
  equation : cm U ((forgetAb R).map C.f) 1 gap = d (ab C.X₂) U 0 lift

variable {s : Γ C.X₃}

def ofLift (b : cochains C.X₂ U 0)
    (hb : cm U ((forgetAb R).map C.g) 0 b = augmentation (ab C.X₃) U s) :
    Representative C s U := by
  have hc : d (ab C.X₃) U 0 (cm U ((forgetAb R).map C.g) 0 b) = 0 := by
    rw [hb]
    exact augmentation_closed _ _ _
  let ex := shift_up (forgetExact h) b hc
  exact ⟨b,hb,ex.choose,ex.choose_spec.1,ex.choose_spec.2.symm⟩

include h in
theorem exists_representative (s : Γ C.X₃) :
    ∃ U : X → Opens X, iSup U = ⊤ ∧ Nonempty (Representative C s U) := by
  have := (forgetExact h).epi_g
  obtain ⟨U,hu,b,hb⟩ := lift_section (C.map (forgetAb R)).g s
  exact ⟨U,hu,⟨ofLift h (s := s) b hb⟩⟩

namespace Representative
variable (r : Representative C s U)

def classOf : Hc (ab C.X₁) U 1 := cl r.gap r.closed

theorem formula (hu : iSup U = ⊤) :
    kappa (ab C.X₁) 1 hu r.classOf =
      Underlying.compare C.X₁ 1 (obstruction h s) := by
  rw [compare]
  exact boundary_on_sections (forgetExact h) hu s r.lift r.lifts r.gap r.closed r.equation

include h in
theorem zero_iff (hu : iSup U = ⊤) :
    r.classOf = 0 ↔ ∃ t : Γ C.X₂, C.g.val.app (op ⊤) t = s := by
  rw [← Obstruction.zero_iff h,← (degree_one_inj (ab C.X₁) hu).eq_iff,
    map_zero,r.formula h hu]
  exact map_eq_zero_iff _ (Underlying.compare C.X₁ 1).injective

end Representative

end ANNS.ChapterII.SheafModules.Obstruction
