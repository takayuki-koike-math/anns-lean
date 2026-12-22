module

public import ANNS.ChapterIII.WeierstrassLineFrames

/-! # ANNS v1.2 p.516. The isomorphism with the divisor line of 3[o] -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective HolBundle ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry AnalyticGeometry.CurveIndex
open QuotientCoherence (germAt)
open scoped PeriodPair LinearAlgebra.Projectivization

variable (L : PeriodPair)


attribute [local instance] compactTorus connectedTorus hausdorffTorus
open LocalEquation Fractions Principal Along
open scoped nonZeroDivisors

open Cartier

private theorem compare_charts {R : LocRingSpC} {D : Cartier.Divisor R}
    (U : Fin 2 → Opens R.space) {B : Modules.Mod R.space.toRingedSpace}
    {f : (M R (U 1))ˣ} {g : (M R (U 0))ˣ}
    (hf : Defines D f) (hg : Defines D g)
    (b : ∀ i, Descent.Frame B (U i)) (hc : iSup U = ⊤)
    (he : ∀ (W : Opens R.space) (i : W ≤ U 1) (j : W ≤ U 0),
      Twist.Eqn.change hf hg i j = Descent.Frame.trans (b 1) (b 0) i j) :
    Nonempty (Twist.sheaf D ≅ B) := by
  let a : ∀ i, Descent.Frame (Twist.sheaf D) (U i) := fun i ↦
    Fin.cases (Twist.chart hg).lineFrame
      (fun j ↦ Fin.cases (Twist.chart hf).lineFrame (fun k ↦ Fin.elim0 k) j) i
  exact PointOnLine.two_frame_iso (U:=U) a b hc he

theorem divisorSheaf_iso :
    Nonempty (Twist.sheaf (divisorThree L) ≅ (hyperplane L).sheaf) :=
  compare_charts (R := surface L) (patches L) (B := (hyperplane L).sheaf)
    (defines_near L) (defines_away L) (hyperplaneFrame L)
    (two_patches L) (fun _ i j ↦ transition_equal L i j)

abbrev tripleLine := Twist.bundle (torusAtlas L) (divisorThree L)

theorem triple_iso : Isomorphic (tripleLine L) (hyperplane L) := by
  apply (isomorphic_iff _ _).mpr
  exact ⟨(Twist.sectionIso (A:=torusAtlas L) (divisorThree L)).symm ≪≫
    (divisorSheaf_iso L).some⟩

theorem weil_three :
    toWeil (smooth L) (divisorThree L) = (3 : ℕ) • single (origin L) := by
  rw [divisorThree,pow_succ,pow_two,toWeil_mul,toWeil_mul,divisorOne,point_order]
  simp [origin,succ_nsmul]

theorem three_class :
    Line.cl (hyperplane L) = lineOf (smooth L) ((3 : ℕ) • single (origin L)) := by
  refine ((Line.eq_iff _ _).mpr (triple_iso L)).symm.trans ?_
  rw [← weil_three]
  change Line.cl (Twist.bundle (torusAtlas L) (divisorThree L)) =
    Twist.pic (ofWeil (smooth L) (toWeil (smooth L) (divisorThree L)))
  rw [ofWeil_toWeil,Twist.bundle_class]

end ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane
