module

public import ANNS.ChapterIII.WindowKernel

/-! # ANNS III.2.34. The restricted ideal on arbitrary opens and pullback of equations -/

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

variable (J : DefiningIdeal R) (U : Opens R.space)

def onWindowIdeal (W : Opens (R.restrict U).space) : Ideal (Sections (R.restrict U).space W) :=
  ⨅ p : W, Ideal.comap ((R.restrict U).space.presheaf.germ W p.val p.property).hom
    (idealAt J U p.val)

theorem mem_window {W : Opens (R.restrict U).space} (s : Sections (R.restrict U).space W) :
    s ∈ onWindowIdeal J U W ↔ ∀ p : W, down U p.val
      ((R.restrict U).space.presheaf.germ W p.val p.property s) ∈ J.atPoint
        (show U from p.val).val :=
  Submodule.mem_iInf _

theorem window_kernel (W : Opens (R.restrict U).space) (s : Sections (R.restrict U).space W) :
    s ∈ onWindowIdeal J U W ↔ (inside J U).val.c.app (op W) s = 0 := by
  let u := inside J U
  have g (p : (source J U).space) (hp : u.val.base p ∈ W) :
      (R.restrict U).space.presheaf.germ W (u.val.base p) hp s ∈ idealAt J U (u.val.base p) ↔
      (source J U).space.presheaf.germ ((Opens.map u.val.base).obj W) p hp
        (u.val.c.app (op W) s) = 0 := by
    rw [← inside_kernel J U p,RingHom.mem_ker]
    exact iff_of_eq (congrArg (· = 0)
      (PresheafedSpace.stalkMap_germ_apply u.val.toHom W p hp s))
  rw [onWindowIdeal,Submodule.mem_iInf]
  constructor
  · intro hs
    apply TopCat.Presheaf.section_ext (source J U).space.sheaf ((Opens.map u.val.base).obj W)
    intro p hp
    rw [map_zero]
    exact (g p hp).mp (hs ⟨u.val.base p,hp⟩)
  intro hs
  rintro ⟨x,hx⟩
  by_cases h : (show U from x).val ∈ J.support
  · obtain ⟨p,rfl⟩ := (show x ∈ Set.range u.val.base by rw [inside_range J U]; exact h)
    apply (g p hx).mpr
    rw [hs,map_zero]
  change _ ∈ idealAt J U x
  rw [idealAt_off J U x h]
  exact Submodule.mem_top

end LocalCoordinates

end ANNS.ChapterIII.ComplexGeometry
