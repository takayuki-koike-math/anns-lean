module

public import ANNS.ChapterII.SectionObstructionSections

/-! # ANNS II.3.61, II.3.80, II.3.108. A gluing criterion involving only ordinary twofold intersections. -/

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

theorem overlap_ext {p q : cochains M U 1} (e : ∀ i j,
    overlap i j (inf_le_left : U i ⊓ U j ≤ U i) inf_le_right p =
      overlap i j inf_le_left inf_le_right q) : p = q := by
  funext t
  have eq : t = ![t 0,t 1] := by funext i; fin_cases i <;> rfl
  suffices ∀ i j, p ![i,j] = q ![i,j] by rw [eq]; apply this
  intro i j
  have k : meet U ![i,j] ≤ U i ⊓ U j :=
    le_inf (fun _ hx ↦ hx 0) (fun _ hx ↦ hx 1)
  have z := congrArg (res (ab M).obj k) (e i j)
  unfold overlap edge part at z
  rwa [res_res,res_res,res_id,res_id] at z

variable {s : Γ C.X₃}

theorem corrected_iff (p : cochains M U 1) :
    (∃ a, d (ab M) U 0 a = p) ↔
    ∃ a : ∀ i, sectionAt M (U i), ∀ i j,
      overlap i j (inf_le_left : U i ⊓ U j ≤ U i) inf_le_right p =
        res (ab M).obj inf_le_right (a j) - res (ab M).obj inf_le_left (a i) := by
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨fun i ↦ point (ab M).obj U a i le_rfl,?_⟩
    intro i j
    rw [point_res,point_res]
    exact delta_zero (ab M).obj U a i j _ _
  · rintro ⟨a,ha⟩
    refine ⟨vertices (ab M) a,overlap_ext ?_⟩
    intro i j
    rw [ha]
    exact (delta_zero (ab M).obj U (vertices (ab M) a) i j _ _).trans
      (by rw [point_vertices,point_vertices])

end ANNS.ChapterII.SheafModules.Obstruction
