module

public import ANNS.ChapterIII.PlaneCurveUnique
public import ANNS.ChapterIII.CurveEllipticGenus

/-! # ANNS Exercise III.3. The resolved prime maps homeomorphically to the actual zero set -/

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

open QuotientCoherence (germAt)
open LocalEquation Fractions Principal Along LocRingSpC
attribute [local instance] PlaneCurve.countable PlaneCurve.connects
variable {d : ℕ} {i j : Ind} {x : Plane} {T : Opens Plane}

open Integration CurveIndex Intersection Weil

def smoothHomeo (P : Component R) (hs : Smooth P) : (branch P).Y ≃ₜ P.val :=
  let s := res P (compactPrime P)
  let e : s.good = ⊤ := top_unique (fun y _ => s.good_iff.mpr
    (hs ((s.image P.property.1).le (mem_range_self y))))
  (Homeomorph.Set.univ _).symm.trans ((Homeomorph.setCongr (congrArg (fun U : Opens s.domain.space =>
    (U : Set s.domain.space)) e.symm)).trans (s.regularHomeo.trans
      (Homeomorph.setCongr (Set.Subset.antisymm (SmoothLocus.regularPart_sub P.property.1) hs))))

theorem smoothHomeo_apply (P : Component R) (hs : Smooth P) (y : (branch P).Y) :
    (smoothHomeo P hs y).val = (branch P).toFun y := rfl

namespace Equation
variable (f : Equation d) (hd : 1 ≤ d)

noncomputable def prime : Component R := Classical.choose (f.exists_prime hd)
theorem active_prime : f.weil.val (f.prime hd) ≠ 0 := Classical.choose_spec (f.exists_prime hd)

abbrev curve := branch (f.prime hd)

def toLocus (hs : f.Nonsingular) : (f.curve hd).Y ≃ₜ f.locus :=
  (smoothHomeo _ (f.smooth hs (f.active_prime hd))).trans
    (Homeomorph.setCongr (f.locus_eq hs (f.active_prime hd)).symm)

theorem toLocus_apply (hs : f.Nonsingular) (y : (f.curve hd).Y) :
    (f.toLocus hd hs y).val = (f.curve hd).toFun y := rfl

theorem compact : IsCompact f.locus :=
  f.support ▸ (show IsCompact (Weil.support f.weil) from (cycle f.weil).compact)

theorem genus_independent (hs : f.Nonsingular) {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] {B : Atlas Y} (b : B.Pure 1) (e : Y ≃ₜ f.locus) :
    genus B = genus (f.curve hd).atlas :=
  genus_homeomorph b (f.curve hd).pure (e.trans (f.toLocus hd hs).symm)

end Equation

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PlaneCurve
