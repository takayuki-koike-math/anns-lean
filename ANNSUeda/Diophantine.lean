module

public import ANNSUeda.PicardMetric
public import ANNSUeda.Monodromy

/-! # ANNS IV.8.13. The Diophantine case for pullbacks to a covering. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


variable [T2Space X]
open Ueda.Manuscript (surfaceCartanCore_from_anns)
variable (hs : Smooth C) (hc : IsCompact C)

variable {J : Type} {Ω : Set X} {A : System C J Ω}

/-- IV.8.13(ii), using the rank-one lower bound in the last sentence of the theorem. -/
theorem theorem_8_13_ii (hk : _root_.IsConnected C) (ha : A.Order 1) (hi : A.Infinite)
    (d : Ordinary.EuclideanPicardMetric (Pic C))
    (hd : letI := d.metric
      ∃ c α : ℝ,0 < c ∧ 0 < α ∧ ∀ n : ℕ,1 ≤ n → c * (n : ℝ) ^ (-α) ≤
        dist 1 ((⟨normal hs hc,ha.unitary hs hc⟩ : (Pic C).UnitaryClass) ^ n)) :
    A.Linearizes ∧ A.Foliates :=
  arithmetic_linearization hs hc hk (ha.unitary hs hc) d hd ha hi

namespace Pullback
variable {d : Ordinary.EuclideanPicardMetric (Pic C)}
  (F : Ordinary.FullEuclideanCover (Pic C) d) {Y : Type} [TopologicalSpace Y]
  (π : C(Y,↥C))

/-- Cover by inverse images of a full flat cover. -/
def patches (i : F.cover.Index) := π ⁻¹' F.cover.center C i

def refinement : Flat.Refinement (F.cover.center C) (patches F π) where
  map := π
  continuous := π.continuous
  index := id
  subordinate _ _ h := h

/-- Pullback of the class of the *actual* normal module, on that cover. -/
def line (hu : Unitary hs hc) : Flat.Class (patches F π) :=
  (refinement F π).pullClass _ _ (F.classEquiv.symm ⟨normal hs hc,hu⟩)

theorem descend (hu : Unitary hs hc) (e : Flat.EuclideanClassMetric (patches F π))
    (hd : letI := e.metric; Ordinary.IsDiophantine (line hs hc F π hu)) :
    Arithmetic hs hc hu d := by
  let N : (Pic C).UnitaryClass := ⟨normal hs hc,hu⟩
  have h := SmallDivisor.refinement (refinement F π) F.sourceMetric e (F.classEquiv.symm N) hd
  have r := (F.diophantine_iff (F.classEquiv.symm N)).mpr h
  rw [F.classEquiv.apply_symm_apply] at r
  exact r

end Pullback

/-- The rank-one pullback in (323). The implication uses only continuity
of the covering map and works without any injectivity of pullback on the Picard group. -/
theorem theorem_8_13_ii_cover (hk : _root_.IsConnected C) (ha : A.Order 1) (hi : A.Infinite)
    {Y : Type} [TopologicalSpace Y] (π : C(Y,↥C))
    {d : Ordinary.EuclideanPicardMetric (Pic C)} (F : Ordinary.FullEuclideanCover (Pic C) d)
    (e : Flat.EuclideanClassMetric (Pullback.patches F π))
    (hd : letI := e.metric; Bound323 (Pullback.line hs hc F π (ha.unitary hs hc))) :
    A.Linearizes ∧ A.Foliates :=
  arithmetic_linearization hs hc hk (ha.unitary hs hc) d
    (Pullback.descend hs hc F π (ha.unitary hs hc) e (by
      let _ := e.metric
      exact Bound323.arithmetic hd)) ha hi

end
end ANNS.ChapterIV.SmoothCurve
