module

public import ANNS.ChapterIII.CurveEffectiveGrowth

/-! # ANNS v1.2 p.517, III.2.178. An obstruction to a zero of a differential in genus one -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
open Descent CurveIndex

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : Atlas X} (b : A.Pure 1)
attribute [local instance] CurveIndex.carrierCompact
variable [SecondCountableTopology X] [ConnectedSpace X]


open Weil Principal

omit [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X] in
theorem remove_one (D : Weil.Divisor A.object) (hd : Effective D) (hn : D ≠ 0) :
    ∃ P : Component A.object, Effective (D - single P) := by
  have hs : ∃ P : Component A.object, D.val P ≠ 0 := by
    by_contra! hz
    exact hn (Weil.ext hz)
  obtain ⟨P,hP⟩ := hs
  refine ⟨P,fun Q ↦ ?_⟩
  change 0 ≤ D.val Q - (single P).val Q
  rw [single_apply]
  by_cases e : Q = P
  · subst Q
    simp only [ite_true]
    have := hd P
    omega
  simp [e,hd Q]

/-- If K = P + E with E effective, then sections of E include the constants,
while sections of P inject into the space of differentials. -/
theorem canonical_split (P : Component A.object) (E : Weil.Divisor A.object)
    (he : Effective E) (hs : canonicalClass b =
      lineOf A.manifold (single P) + lineOf A.manifold E) :
    1 ≤ hZero A.object (canonicalClass b - lineOf A.manifold (single P)) ∧
      hZero A.object (lineOf A.manifold (single P)) ≤ genus A := by
  constructor
  · rw [hs,add_sub_cancel_left]
    exact effective_section b E he
  rw [← hZero_canonical b,hs]
  exact monotone_of_effective b E he _

/-- The one-point exact sequence in genus one contradicts the two inequalities. -/
theorem no_canonical_split (hg : genus A = 1) (P : Component A.object)
    (E : Weil.Divisor A.object) (he : Effective E) :
    canonicalClass b ≠ lineOf A.manifold (single P) + lineOf A.manifold E := by
  intro hs
  obtain ⟨lo,hi⟩ := canonical_split b P E he hs
  have h := increments b 0 P
  rw [zero_add,index_trivial b,index_rr b] at h
  omega

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes
