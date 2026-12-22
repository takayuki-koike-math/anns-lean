module

public import ANNS.ChapterIII.LineSectionZeros
public import ANNS.ChapterIII.CompactDivisorClass

/-! # ANNS III.2, (197). Matching the transition units of the zero divisor and the given invertible sheaf -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open QuotientCoherence (germAt germAt_res)
open Descent.Frame (sec resR resM)
open Along LocalEquation
namespace Section
variable {M : Mod R} (c : Framing M) (s : sec M ⊤)

variable (h : IsComplexManifold R) [PreconnectedSpace R.space] (hs : s ≠ 0)
open Fractions Cartier Cartier.Twist

theorem eq_change {W : Opens R.space} {i j : c.I} (a : W ≤ c.family i) (b : W ≤ c.family j) :
    Eqn.change (defines c s h hs i) (defines c s h hs j) a b =
      Frame.trans (c.frame i) (c.frame j) a b := by
  apply holUnits_injective R W
  rw [Eqn.ratio,lift_cut,lift_cut]
  have cancel {G : Type} [Group G] (x y z : G) (he : x = z * y) : x / y = z := by
    rw [he,mul_div_cancel_right]
  apply cancel
  apply Units.ext
  change incl R W (cut a (localValue c s i)) =
    incl R W (Frame.trans (c.frame i) (c.frame j) a b).val * incl R W (cut b (localValue c s j))
  rw [← map_mul,transition]

theorem cocycle_eq : cochain (defines c s h hs) = c.a := by
  funext t
  rw [cochain,eq_change]
  rfl

include c s h hs in
theorem picard (m : Modules.Invertible M) :
    pic (divisor c s h hs) = lineClass M m := by
  apply (remark_3_104 R.space.toRingedSpace).injective
  rw [pic_cech c.total (defines c s h hs),remark_3_104_apply m c]
  change leg _ 1 c.total (Comparison.cl _ _) =
    leg _ 1 c.total (Comparison.cl c.a c.closed)
  exact congrArg _ (by congr 1; exact cocycle_eq c s h hs)

include s hs in
theorem effective_class (h : IsComplexManifold R) (m : Modules.Invertible M) :
    ∃ D : Weil.Divisor R,Weil.Effective D ∧ lineOf h D = lineClass M m := by
  obtain ⟨a⟩ := Framing.frames_iff.mpr m
  let J := divisor a s h hs
  refine ⟨toWeil h J,(effective_compare h J).mp (effective a s h hs),?_⟩
  change pic (ofWeil h (toWeil h J)) = _
  rw [ofWeil_toWeil]
  exact picard a s h hs m

end Section

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex