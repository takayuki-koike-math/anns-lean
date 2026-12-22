module

public import ANNS.ChapterIII.CurveSmallDegree

/-! # ANNS v1.2 p.517, III.2.178. Monotonicity of the number of sections at a single point -/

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


open Principal DefiningIdeal KodairaEmbedding

attribute [local instance] ANNS.ChapterII.sections_additive

theorem section_bound {R : LocRingSpC} {M N : Mod R} (f : M ⟶ N)
    (hf : Mono ((sections R).map f)) (hn : FinitePair R N) :
    Scalar.dim R.scalar ((sections R).obj M) ≤ Scalar.dim R.scalar ((sections R).obj N) := by
  let _ := Scalar.scalars R.scalar ((sections R).obj M)
  let _ := Scalar.scalars R.scalar ((sections R).obj N)
  let _ : FiniteDimensional ℂ ((sections R).obj N) := hn.1
  have hi : Injective (Scalar.convert R.scalar ((sections R).map f)) :=
    (ModuleCat.mono_iff_injective ((sections R).map f)).mp hf
  exact LinearMap.finrank_le_finrank_of_injective hi

omit [ConnectedSpace X] in
theorem subtract (x : X) (L : Picard.Classes A.object) :
    hZero A.object (L - lineOf A.manifold (single (point A.manifold (A.pure_iff.mpr b) x))) ≤
      hZero A.object L := by
  let _ : T1Space A.object.space := inferInstanceAs (T1Space X)
  refine Quotient.inductionOn L ?_
  rintro ⟨M,m⟩
  change hZero A.object (lineClass M m - _) ≤ hZero A.object (lineClass M m)
  rw [← Fiber.kernel_class (R:=A.object) x A.manifold (A.pure_iff.mpr b) m]
  have hs := quotient_short (Fiber.cut (R:=A.object) x M) (Fiber.mono (R:=A.object) x m)
  exact section_bound (Fiber.cut (R:=A.object) x M) (proposition_3_47_iii_zero (sections A.object) hs).1 (finite_pair b m)

include b in
omit [ConnectedSpace X] in
theorem add_point (L : Picard.Classes A.object) (P : Weil.Component A.object) :
    hZero A.object L ≤ hZero A.object (L + lineOf A.manifold (single P)) := by
  obtain ⟨x,rfl⟩ := point_surj A.manifold (A.pure_iff.mpr b) P
  simpa only [add_sub_cancel_right] using
    subtract b x (L + lineOf A.manifold (single (point A.manifold (A.pure_iff.mpr b) x)))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes
