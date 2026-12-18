module

public import ANNS.ChapterIII.PulledEquations
public import ANNS.ChapterIII.ScalarGerm

/-! # ANNS III.2.34. Functoriality of local sections transported to global sections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace LocalCoordinates

open Atlas

variable {Ω : Opens (H n)} {Δ : Opens (H m)}

variable {S : LocRingSpC}

theorem pull_comp (u : S ⟶ T) (i : T ⟶ R) (s : Sections R.space ⊤) :
    pull (u ≫ i) s = pull u (pull i s) := rfl

theorem pull_local (u : S ⟶ T) (i : T ⟶ R) (hi : ∀ p : T.space, i.val.base p ∈ U)
    (s : Sections R.space U) :
    pull u (ClosedChart.pull i hi s) =
      ClosedChart.pull (u ≫ i) (fun p ↦ hi (u.val.base p)) s := by
  apply TopCat.Presheaf.section_ext S.space.sheaf ⊤
  intro p _
  change globalGerm S p (pull u _) = _
  refine (local_global u p _).symm.trans (Eq.trans ?_
    (ClosedChart.germ_pull (u ≫ i) (U := U) (fun p ↦ hi (u.val.base p)) s p).symm)
  rw [LocRingSpC.comp_stalk]
  exact congrArg (localMap u p) (ClosedChart.germ_pull i hi s (u.val.base p))

theorem pull_congr (a b : S ⟶ R) (e : a = b) (ha : ∀ p : S.space, a.val.base p ∈ U)
    (hb : ∀ p : S.space, b.val.base p ∈ U) (s : Sections R.space U) :
    ClosedChart.pull a ha s = ClosedChart.pull b hb s := by
  subst b
  rfl

theorem pull_app (u : S ⟶ T) (i : T ⟶ R)
    (hi : ∀ p : S.space, i.val.base (u.val.base p) ∈ U) (s : Sections R.space U) :
    ClosedChart.pull (u ≫ i) hi s = ClosedChart.pull u
      (U := (Opens.map i.val.base).obj U) hi (i.val.c.app (op U) s) := by
  apply TopCat.Presheaf.section_ext S.space.sheaf ⊤
  intro p _
  refine (ClosedChart.germ_pull (u ≫ i) (U := U) hi s p).trans (Eq.trans ?_
    (ClosedChart.germ_pull u (U := (Opens.map i.val.base).obj U) hi (i.val.c.app (op U) s) p).symm)
  rw [LocRingSpC.comp_stalk]
  exact congrArg (localMap u p)
    (PresheafedSpace.stalkMap_germ_apply i.val.toHom U (u.val.base p) (hi p) s)

theorem pull_res (u : S ⟶ R) (hu : ∀ p : S.space, u.val.base p ∈ U)
    (s : Sections R.space ⊤) :
    ClosedChart.pull u hu (R.space.presheaf.map (homOfLE le_top).op s) = pull u s := by
  apply TopCat.Presheaf.section_ext S.space.sheaf ⊤
  intro p _
  refine (ClosedChart.germ_pull u hu _ p).trans ?_
  rw [R.space.presheaf.germ_res_apply]
  exact local_global u p s

end LocalCoordinates

end ANNS.ChapterIII.ComplexGeometry
