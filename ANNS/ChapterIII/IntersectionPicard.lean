module

public import ANNS.ChapterII.FramePullbackPicard
public import ANNS.ChapterIII.CurveOrders
public import ANNS.ChapterIII.DivisorPullLine

/-! # ANNS III.2.142. Restriction of Picard classes, including the case when a divisor contains the curve -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open Cartier.Pullback
def restrictLine (f : T ⟶ R) : Picard.Classes R →+ Picard.Classes T :=
  FramePullback.picMap (ringed f)

theorem restrict_id (L : Picard.Classes R) :
    restrictLine (𝟙 R) L = L :=
  FramePullback.picMap_id L

theorem restrict_comp (g : S ⟶ T) (f : T ⟶ R) (L : Picard.Classes R) :
    restrictLine (g ≫ f) L = restrictLine g (restrictLine f L) :=
  FramePullback.picMap_comp (ringed g) (ringed f) L

theorem restrict_apply (f : T ⟶ R) {M : Mod R} (m : Modules.Invertible M) :
    restrictLine f (lineClass M m) =
      lineClass ((Modules.inverse (ringed f)).obj M) (FramePullback.invertible (ringed f) m) :=
  FramePullback.picMap_apply _ m

theorem restrict_cartier (f : T ⟶ R) (D : Cartier.Divisor R) :
    restrictLine f (Cartier.Twist.pic D) =
      lineClass (inverseLine f D) (inverse_rank f D) :=
  restrict_apply f (Cartier.Twist.rank D)

theorem restrict_isPull (h : IsComplexSpace R) (k : IsComplexSpace T)
    {f : T ⟶ R} {D : Cartier.Divisor R} {E : Cartier.Divisor T} (p : IsPull f D E) :
    restrictLine f (Cartier.Twist.pic D) = Cartier.Twist.pic E := by
  rw [restrict_cartier]
  exact (class_eq_iff _ (Cartier.Twist.rank E)).mpr ⟨lineIso h k p⟩

theorem restrict_weil (h : IsComplexManifold R) (k : IsComplexManifold T)
    {f : T ⟶ R} (D : Weil.Divisor R) {E : Cartier.Divisor T}
    (p : IsPull f (Cartier.ofWeil h D) E) :
    restrictLine f (lineOf h D) = lineOf k (Cartier.toWeil k E) := by
  change restrictLine f (Cartier.Twist.pic _) =
    Cartier.Twist.pic (Cartier.ofWeil k (Cartier.toWeil k E))
  rw [Cartier.ofWeil_toWeil]
  exact restrict_isPull (example_2_31_i h) (example_2_31_i k) p

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection