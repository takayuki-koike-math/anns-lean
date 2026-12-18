module

public import ANNS.ChapterIII.WindowSections
public import ANNS.ChapterIII.VanishesStalk

/-! # ANNS III.2.34. Pullback as a sheaf condition, a stalk condition and a universal property -/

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

open LocalComparison

variable (J : DefiningIdeal R) (K : DefiningIdeal T) (F : R.restrict U ⟶ T)

def PullsOn : Prop :=
  ∀ (D : Opens T.space) (s : Sections T.space D), s ∈ K.onOpen D →
    F.val.c.app (op D) s ∈ onWindowIdeal J U ((Opens.map F.val.base).obj D)

theorem pullsOn_iff : PullsOn J K F ↔ K.Vanishes (inside J U ≫ F) :=
  forall_congr' fun D ↦ forall_congr' fun s ↦ imp_congr_right fun _ ↦
    window_kernel J U _ (F.val.c.app (op D) s)

theorem inducesOn_iff : PullsOn J K F ↔
    ∃! g : source J U ⟶ K.object, g ≫ K.inclusionMap = inside J U ≫ F :=
  (pullsOn_iff J K F).trans (K.universal _)

theorem pullsOn_germs : PullsOn J K F ↔
    ∀ x : U, ∀ z ∈ K.atPoint (F.val.base x),
      down U x (F.val.stalkMap x z) ∈ J.atPoint x.val := by
  rw [pullsOn_iff,K.vanishes_stalk]
  constructor
  · intro h x z hz
    by_cases hx : x.val ∈ J.support
    · obtain ⟨p,rfl⟩ := (show x ∈ Set.range (inside J U).val.base by rw [inside_range]; exact hx)
      have he := h p hz
      rw [LocRingSpC.comp_stalk] at he
      exact (inside_kernel J U p).le he
    rw [J.off_support hx]
    exact Submodule.mem_top
  intro h p z hz
  rw [LocRingSpC.comp_stalk]
  exact (inside_kernel J U p).ge (h _ z hz)

end LocalCoordinates

end ANNS.ChapterIII.ComplexGeometry
