module

public import ANNS.ChapterIII.PlaneCurveCech
public import ANNS.ChapterIII.PlaneCurveDet

/-! # ANNS Exercise III.3. The canonical bundle of the projective plane -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

open Set Filter Function TopologicalSpace
open scoped Topology Classical ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective ProjectiveAtlas ProjectiveMetric HolBundle
open scoped LinearAlgebra.Projectivization Manifold
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200

open ANNS.ChapterII.SheafModules OrderedCech OrderedCech.Comparison Descent
open HolBundle.Line
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {A : Atlas X} {ι : Type} {W : ι → Opens X}

theorem power_rule (L M : HolBundle.Object A 1) (c : iSup W = ⊤)
    (r : ChangeIndex L W) (s : ChangeIndex M W) (k : ℕ)
    (u : ι → X → ℂ) (hu : ∀ i,∀ x ∈ W i, A.Good (u i) x)
    (hn : ∀ i,∀ x ∈ W i,u i x ≠ 0)
    (he : ∀ i j (x : X),x ∈ W i → x ∈ W j →
      u j x * (L.data.transition (r.index i) (r.index j) x).val 0 0 =
        u i x * (M.data.transition (s.index i) (s.index j) x).val 0 0 ^ k) :
    Line.cl L = k • Line.cl M := by
  apply (remark_3_104 _).injective
  rw [map_nsmul]
  change cechIso A (bundleClass L) = k • cechIso A (bundleClass M)
  rw [pulled_cech L r c,pulled_cech M s c,← map_nsmul,← class_power]
  refine congrArg _ (Eq.symm (Adjunction.gauge_compare u hu hn _ _ _ _ ?_))
  intro i j x
  change u j x.val * readUnit (A:=A) (pulled L r ![i,j]) x =
    u i x.val * readUnit (A:=A) (k • pulled M s ![i,j]) x
  rw [read_pow,pulled_value,pulled_value]
  exact he i j x.val (x.property 0) (x.property 1)

abbrev ambient := TopCat.of Plane

def topFrames : ChangeIndex (X:=ambient) canonical windows where
  index := axis
  le i := le_of_eq (canonical_window i).symm

def tautFrames : ChangeIndex (X:=ambient) taut windows where
  index := pivot
  le _ := le_rfl

theorem canonical_class : Line.cl canonical = (3:ℕ) • Line.cl taut :=
  power_rule (X:=ambient) canonical taut cover_windows topFrames tautFrames 3
    (fun i _ => sign i) (fun i _ _ => Atlas.good_const (sign i)) (fun i _ _ => sign_ne i)
    (fun _ _ _ hi hj => canonical_coefficient hi hj)

theorem canonical_iso : HolBundle.Isomorphic canonical (Line.power taut 3) := by
  rw [← Line.eq_iff,canonical_class,power_class]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
