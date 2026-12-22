module

public import ANNS.ChapterIII.UnitaryFlatValues
public import ANNS.ChapterIII.BundleNilpotents

/-! # ANNS III.2.123. The residue test loses information at a double point -/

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

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

namespace SpaceBundle

open RankDescent Descent Descent.Frame Bundle Matrix
open scoped CousinData.Vector Bundle

variable {X : LocRingSpC} {D E : Opens X.space} {r : ℕ}

namespace Flat
variable {M : Modules.Mod X.space.toRingedSpace}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
set_option maxHeartbeats 1920000

variable {g k : Mat X r D}

theorem germ_eq_constant (h : OnOverlap X g) (x : D) (i j : Fin r) :
    germAt X x.property (g.val i j) =
      germAt X (show x.val ∈ (⊤ : Opens X.space) from trivial)
        (X.scalar (value (X := X) g x i j)) := by
  obtain ⟨V,hx,l,u,hu⟩ := h x
  have hv := on_piece (X := X) (g := g) l u hu ⟨x.val,hx⟩
  change value (X := X) g x = u.val at hv
  rw [hv, ← germAt_res l hx (g.val i j)]
  have he : X.space.presheaf.map (homOfLE l).op (g.val i j) = constant X V (u.val i j) :=
    hu i j
  rw [he]
  exact germAt_res le_top hx (X.scalar _)

theorem ext (hg : OnOverlap X g) (hk : OnOverlap X k)
    (eq : ∀ x : D, value (X := X) g x = value (X := X) k x) : g = k := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply TopCat.Presheaf.section_ext X.space.sheaf D
  intro p hp
  have e := germ_eq_constant hg ⟨p,hp⟩ i j
  rw [eq] at e
  exact e.trans (germ_eq_constant hk ⟨p,hp⟩ i j).symm

theorem one (X : LocRingSpC) (D : Opens X.space) (r : ℕ) :
    OnOverlap X (1 : Mat X r D) := by
  intro x
  refine ⟨D,x.property,le_rfl,1,?_⟩
  intro i j
  rw [map_one]
  change (1 : Matrix (Fin r) _ (Sections X.space D)) i j =
    constant X D ((1 : Matrix (Fin r) _ ℂ) i j)
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

open Atlas.DoublePoint

theorem double_point :
    ∃ g : Mat (power 1).object 1 ⊤, ¬ OnOverlap (power 1).object g ∧
      ∀ x, value (X := (power 1).object) g x = 1 := by
  obtain ⟨g,ne,h⟩ := nonreduced
  refine ⟨g,fun e ↦ ne (ext e (one _ _ _) (fun x ↦ ?_)),fun x ↦ ?_⟩
  · unfold value
    rw [h,map_one]
  · unfold value
    rw [h]
    rfl

end Flat

end SpaceBundle

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
