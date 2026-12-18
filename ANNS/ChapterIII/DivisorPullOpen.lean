module

public import ANNS.ChapterIII.DivisorFullPull

/-! # ANNS III.2.70. Total pullback on every open set and the action on its Cartier stalks -/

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

open LocalCoordinates

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

namespace Pullback

variable {D E : Divisor R} {φ : T ⟶ R} {F G : Divisor T} {y : T.space} {Z : Opens T.space}

theorem Full.regular (h : Full φ) {s : Sections R.space U} (hs : Regular R s)
    (i : Z ≤ pre φ U) : Regular T (read φ i s) := by
  intro p
  rw [germ_read]
  exact h p.val (hs ⟨_,i p.property⟩)

abbrev above (φ : T ⟶ R) {U : Opens R.space} (p : pre φ U) : U := ⟨φ.val.base p.val,p.property⟩

def Full.image (h : Full φ) (d : Section R U) (p : pre φ U) : Fiber T p.val :=
  ((h p.val).carries (d.val (above φ p))).choose

theorem Full.carries (h : Full φ) (d : Section R U) (p : pre φ U) :
    Carries (sharp φ p.val) (d.val (above φ p)) (h.image d p) :=
  ((h p.val).carries _).choose_spec

def Full.sections (h : Full φ) (d : Section R U) : Section T (pre φ U) := by
  refine ⟨h.image d,?_⟩
  intro p
  obtain ⟨V,hv,i,f,hf⟩ := section_equation d (x := φ.val.base p.val) p.property
  obtain ⟨W,hw,j,a,b,ha,hb,e⟩ := local_unit f ⟨_,hv⟩
  let l : pre φ W ≤ pre φ U := fun _ hx ↦ i (j hx)
  refine ⟨pre φ W,hw,homOfLE l,
    liftUnit (h.regular ha le_rfl) / liftUnit (h.regular hb le_rfl),fun z ↦ ?_⟩
  have he : classAt R (U := V) ⟨φ.val.base z.val,j z.property⟩ f =
      d.val (above φ (U := U) ⟨z.val,l z.property⟩) :=
    congrArg (fun g : Section R V ↦ g.val ⟨φ.val.base z.val,j z.property⟩) hf
  have ec := h.carries d ⟨z.val,l z.property⟩
  rw [← he] at ec
  change Carries (sharp φ z.val) (cl _ (atUnit R (U := V)
    ⟨φ.val.base z.val,j z.property⟩ f)) _ at ec
  rw [e ⟨φ.val.base z.val,z.property⟩,fraction_class] at ec
  have hs := (carries_read ha le_rfl (h.regular ha le_rfl) z).div
    (carries_read hb le_rfl (h.regular hb le_rfl) z)
  rw [class_lift,class_lift] at hs
  rw [map_div]
  exact hs.unique ec

theorem Full.evaluate (h : Full φ) (d : Section R U) (p : pre φ U) :
    Carries (sharp φ p.val) (d.val (above φ p)) ((h.sections d).val p) :=
  h.carries d p

end Pullback

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
