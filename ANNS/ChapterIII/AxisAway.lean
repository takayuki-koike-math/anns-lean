module

public import ANNS.ChapterIII.AxisIdeal
public import ANNS.ChapterIII.AxisIntersection

/-! # ANNS III.2.31(iii). Inverting one coordinate recovers the opposite axis -/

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

namespace Node

open Atlas


theorem axis_pure (i : Fin 2) : PureDim (B i).object 1 := by
  let e := (smooth i).closedIso
  intro p
  let q : axis i := e.inv.val.base p
  have h : ModeledAt (smooth i).atlas.object q 1 :=
    (axis_dimension i q) ▸ (smooth i).atlas.modeledAt q
  exact h.ofIsoAt e (congrArg (fun f : (B i).object ⟶ (B i).object ↦ f.val.base p)
    e.inv_hom_id)

def off (i : Fin 2) : Opens (H 2) :=
  ⟨(axis i)ᶜ,(smooth i).closed.isOpen_compl⟩

theorem agree_zero (p : H 2) (h : p ∈ off 1) :
    J.atPoint p = (B 0).atPoint p := by
  rw [node_ideal,axis_ideal,Ideal.span_singleton_mul_right_unit (parameter_unit 1 p h)]

theorem agree_one (p : H 2) (h : p ∈ off 0) :
    J.atPoint p = (B 1).atPoint p := by
  rw [node_ideal,axis_ideal,Ideal.span_singleton_mul_left_unit (parameter_unit 0 p h)]

theorem zero_or (p : H 2) : p = 0 ∨ p ∈ off 1 ∨ p ∈ off 0 := by
  by_cases h : p 1 = 0
  · by_cases k : p 0 = 0
    · left
      funext i
      fin_cases i
      · exact k
      · exact h
    exact Or.inr (Or.inr k)
  exact Or.inr (Or.inl h)

theorem radical (p : H 2) : (J.atPoint p).IsRadical := by
  rcases zero_or p with rfl|h|h
  · exact radical_zero
  · rw [agree_zero p h]; exact radical_stalk A (axis 0) p
  rw [agree_one p h]
  exact radical_stalk A (axis 1) p

theorem reduced : Reduced J.object := J.reduced_iff.mpr fun p ↦ radical p.val

end Node

end ANNS.ChapterIII.ComplexGeometry
