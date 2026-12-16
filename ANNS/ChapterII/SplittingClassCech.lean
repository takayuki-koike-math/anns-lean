module

public import ANNS.ChapterII.SplittingClassDifference
public import ANNS.ChapterII.SectionObstructionCorrect

/-! # ANNS II.3.108. Recover the obstruction from the given cover, without a Leray hypothesis. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.SplittingClass

open Modules Descent Descent.Frame InternalHom
open SheafModules.Obstruction
attribute [local instance] ANNS.ChapterII.sections_additive
universe u
variable {X : RingedSpace.{u}} {M N : Modules.Mod X}
    {C T : ShortComplex (Modules.Mod X)}
    (h : C.ShortExact) (hm : FiniteLocallyFree M) {ι : Type u} {U : ι → Opens X}

namespace Lifts

variable {a : M ⟶ C.X₃} (b : Lifts C a U) {D : Opens X}

open OrderedCech OrderedCech.Comparison

theorem formula (hu : iSup U = ⊤) :
    first (homSheaf M C.X₁) (leg (ab (homSheaf M C.X₁)).obj 1 hu (b.rep h hm).classOf) =
      connecting h hm a :=
  (b.rep h hm).global (post_exact (framed hm) h) hu

theorem zero_iff (hu : iSup U = ⊤) :
    (b.rep h hm).classOf = 0 ↔ ∃ s : M ⟶ C.X₂, s ≫ C.g = a := by
  refine ((b.rep h hm).zero_iff (post_exact (framed hm) h) hu).trans ?_
  exact (SheafModules.Obstruction.zero_iff (post_exact (framed hm) h)
    (globals M C.X₃ a)).symm.trans (lift_iff h hm a)

def onOpen (σ : M.over D ⟶ N.over D) {W : Opens X} (k : W ≤ D) : M.over W ⟶ N.over W :=
  (localHom M N W).symm (resM k (localHom M N D σ))

def Correctable : Prop :=
  ∃ t : ∀ i, M.over (U i) ⟶ C.X₁.over (U i), ∀ i j,
    b.difference h hm i j (inf_le_left : U i ⊓ U j ≤ U i) inf_le_right =
      onOpen (t j) inf_le_right - onOpen (t i) inf_le_left

theorem correctable_iff_class :
    b.Correctable h hm ↔ (b.rep h hm).classOf = 0 := by
  refine Iff.trans ?_ (cl_zero_iff (b.rep h hm).gap (b.rep h hm).closed).symm
  rw [corrected_iff]
  constructor
  · rintro ⟨t,e⟩
    exact ⟨fun i ↦ localHom M C.X₁ (U i) (t i), fun i j ↦
      congrArg (localHom M C.X₁ (U i ⊓ U j)) (e i j)⟩
  · rintro ⟨t,e⟩
    exact ⟨fun i ↦ (localHom M C.X₁ (U i)).symm (t i), fun i j ↦
      congrArg (localHom M C.X₁ (U i ⊓ U j)).symm (e i j)⟩

theorem correctable_iff (hu : iSup U = ⊤) :
    b.Correctable h hm ↔ ∃ t : M ⟶ C.X₂, t ≫ C.g = a :=
  (b.correctable_iff_class h hm).trans (b.zero_iff h hm hu)

theorem split_iff (hq : FiniteLocallyFree C.X₃) (hu : iSup U = ⊤)
    (s : Lifts C (𝟙 C.X₃) U) :
    s.Correctable h hq ↔ Nonempty C.Splitting :=
  (s.correctable_iff h hq hu).trans ((lift_iff h hq (𝟙 C.X₃)).symm.trans
    (SplittingClass.split_iff h hq))

end Lifts

end ANNS.ChapterII.Ringed.SplittingClass
