module

public import ANNS.ChapterIII.UnitaryFlatFrames

/-! # ANNS III.2.123. Residue values and local constancy of unitary flat changes of frame -/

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

variable {g : Mat X r D}

abbrev value (g : Mat X r D) (x : D) := (eval X x g).val

theorem on_piece (k : E ≤ D) (u : unitaryGroup (Fin r) ℂ)
    (h : ∀ i j, (resGL k g).val i j = constant X E (u.val i j)) (z : E) :
    value (X := X) g ⟨z.val,k z.property⟩ = u.val := by
  unfold value
  rw [← eval_res k z g]
  apply Matrix.ext
  intro i j
  change X.value z ((resGL k g).val i j) = _
  rw [h i j,eval_constant]

theorem value_unitary (h : OnOverlap X g) (x : D) :
    value (X := X) g x ∈ unitaryGroup (Fin r) ℂ := by
  obtain ⟨V,hx,k,u,hu⟩ := h x
  exact (on_piece (X := X) (g := g) k u hu ⟨x.val,hx⟩).symm ▸ u.property

theorem locally_constant (h : OnOverlap X g) : IsLocallyConstant (value (X := X) g) := by
  apply (constant_iff _).mp
  rw [example_3_54_sections]
  intro x
  obtain ⟨V,hx,k,u,hu⟩ := h x
  exact ⟨V,hx,homOfLE k,fun y z ↦
    (on_piece (X := X) (g := g) k u hu y).trans
      (on_piece (X := X) (g := g) k u hu z).symm⟩

theorem of_reduced (a : IsComplexSpace X) (b : Reduced X)
    (c : IsLocallyConstant (value (X := X) g))
    (e : ∀ x : D, value (X := X) g x ∈ unitaryGroup (Fin r) ℂ) :
    OnOverlap X g := by
  have h := (constant_iff _).mpr c
  rw [example_3_54_sections] at h
  intro x
  obtain ⟨V,hx,k,hk⟩ := h x
  refine ⟨V,hx,k.le,⟨_,e x⟩,fun i j ↦ ReducedFunctions.ext a b ?_⟩
  intro y
  rw [eval_constant]
  have he := congrArg Units.val (eval_res (X := X) k.le y g)
  exact congrArg (fun t ↦ t i j) (he.trans (hk y ⟨x.val,hx⟩))

theorem reduced_iff (a : IsComplexSpace X) (b : Reduced X) :
    OnOverlap X g ↔ IsLocallyConstant (value (X := X) g) ∧
      ∀ x : D, value (X := X) g x ∈ unitaryGroup (Fin r) ℂ :=
  ⟨fun h ↦ ⟨locally_constant h,value_unitary h⟩,fun h ↦ of_reduced a b h.1 h.2⟩

end Flat

end SpaceBundle

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
