module

public import ANNS.ChapterII.SectionObstructionLocal

/-! # ANNS II.3.61, II.3.80, II.3.108. Construct a signed cocycle from prescribed local sections. -/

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

variable {s : Γ C.X₃} (b : ∀ i, sectionAt C.X₂ (U i))
    (hb : ∀ i, C.g.val.app (op _) (b i) = C.X₃.val.map (homOfLE (le_top : U i ≤ ⊤)).op s)

def ofSections : Representative C s U := by
  refine ofLift h (vertices (ab C.X₂) b) ?_
  funext t
  let k : meet U t ≤ U (t 0) := fun _ hx ↦ hx 0
  change C.g.val.app (op (meet U t)) (C.X₂.val.map (homOfLE k).op (b (t 0))) =
    C.X₃.val.map (homOfLE (le_top : meet U t ≤ ⊤)).op s
  refine (PresheafOfModules.naturality_apply C.g.val (homOfLE k).op (b (t 0))).trans ?_
  rw [hb]
  exact res_res (ab C.X₃).obj k le_top s

variable {D : Opens X}

theorem along_ofSections (i : ι) (k : D ≤ U i) :
    along i k (ofSections h b hb).lift = C.X₂.val.map (homOfLE k).op (b i) :=
  point_vertices (ab C.X₂) b i k

theorem gap_ofSections (i j : ι) (k : D ≤ U i) (l : D ≤ U j) :
    C.f.val.app (op D) (overlap i j k l (ofSections h b hb).gap) =
      res (ab C.X₂).obj l (b j) - res (ab C.X₂).obj k (b i) := by
  rw [Representative.gap_apply,along_ofSections,along_ofSections]
  rfl

theorem Representative.add (r : Representative C s U) (i j k : ι)
    (a : D ≤ U i) (b : D ≤ U j) (c : D ≤ U k) :
    overlap i j a b r.gap + overlap j k b c r.gap = overlap i k a c r.gap :=
  edge_add (ab C.X₁).obj r.gap r.closed i j k a b c

end ANNS.ChapterII.SheafModules.Obstruction
