module

public import ANNS.ChapterII.SectionObstructionRepresentative

/-! # ANNS II.3.61, II.3.80, II.3.108. Comparison and independence without Leray or paracompactness assumptions. -/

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

variable {s : Γ C.X₃} {κ : Type u} {V : κ → Opens X}

def first (M : SheafOfModules.{u} R) : Global (ab M) 1 ≃+ (D R 1).obj M :=
  (AddEquiv.ofBijective (globalMap (ab M) 1).hom
    ((ConcreteCategory.isIso_iff_bijective _).mp (global_degree_one_iso _))).trans
      (Underlying.compare M 1).symm

theorem first_apply (M : SheafOfModules.{u} R) (z : Global (ab M) 1) :
    Underlying.compare M 1 (first M z) = globalMap (ab M) 1 z :=
  (Underlying.compare M 1).apply_symm_apply _

theorem first_natural (g : M ⟶ N) (z : Global (ab M) 1) :
    first N (globalCoeff ((forgetAb R).map g) 1 z) = (D R 1).map g (first M z) := by
  apply (Underlying.compare N 1).injective
  rw [first_apply,global_natural,compare_natural,first_apply]

namespace Representative
variable (r : Representative C s U) (hu : iSup U = ⊤)
include h hu

theorem global :
    first C.X₁ (leg (ab C.X₁).obj 1 hu r.classOf) = obstruction h s := by
  apply (Underlying.compare C.X₁ 1).injective
  rw [first_apply,global_apply,r.formula h hu]

theorem refine (k : Refinement U V) (hv : iSup V = ⊤) (t : Representative C s V) :
    onH (ab C.X₁).obj k 1 r.classOf = t.classOf := by
  apply degree_one_inj (ab C.X₁) hv
  rw [kappa_refine k hu hv,r.formula h hu,t.formula h hv]

theorem independent (t : Representative C s U) : r.classOf = t.classOf := by
  apply degree_one_inj (ab C.X₁) hu
  rw [r.formula h hu,t.formula h hu]

theorem coboundary_iff :
    (∃ a, d (ab C.X₁) U 0 a = r.gap) ↔ ∃ t : Γ C.X₂, C.g.val.app (op ⊤) t = s :=
  (cl_zero_iff r.gap r.closed).symm.trans (r.zero_iff h hu)

end Representative

end ANNS.ChapterII.SheafModules.Obstruction
