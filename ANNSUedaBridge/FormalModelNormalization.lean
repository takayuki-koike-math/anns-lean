module

public import ANNSUedaBridge.FormalModelTower

/-! # ANNS IV.7.4. The formal map is over the curve and tangent to the identity. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open ANNS.ChapterIII.SmallCycles SmoothCurve
open Infinitesimal Ueda.Formal Ueda.Geometry
namespace Data
variable (S : Data) (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ)
variable {n m : ℕ} {a b : ℂ} {x : S.Surface}
variable {p : S.center}

theorem formalIso_param (n : ℕ) (hi : p.val ∈ (S.chart a).source) :
    (S.formalIso hu ha).atPoint n p (Ideal.Quotient.mk _ (S.modelParam hi)) =
      Ideal.Quotient.mk _ (S.inputAt hu ha n p.property hi) := by
  have hj := (S.chart_cover p.val).choose_spec
  refine (S.compare_jet hu ha hi hj (le_refl n) (Ideal.Quotient.mk _ _)).trans ?_
  rw [PointMap.jet_mk,S.toModel_param hu ha hi]

/-- The induced map on the conormal coordinate is the identity. -/
theorem formalIso_linear (hi : p.val ∈ (S.chart a).source) :
    (S.formalIso hu ha).atPoint 1 p (Ideal.Quotient.mk _ (S.modelParam hi)) =
      Ideal.Quotient.mk _ (SmoothCurve.germ S.cover a p.val hi) := by
  rw [S.formalIso_param hu ha 1 hi,← S.inputAt_zero hu ha p.property hi]
  exact Ideal.Quotient.eq.mpr (S.compatible_input hu ha (Nat.zero_le 1) p.property hi)

def overBase (p : S.center) : PointMap p (S.centerEquiv p) where
  f := S.model.zeroSection ∘ S.down
  fixed := rfl
  hol := by
    let := S.lattice.chartedSpace
    exact Eventually.of_forall fun x => (S.model.zero_hol _).comp x (S.down_hol x)
  center := Eventually.of_forall fun _ _ => S.model.zero_mem _

/-- Pullback of a function from the elliptic curve is independent of the formal coordinate. -/
theorem formalIso_base (n : ℕ) (p : S.center) (s : Stalk (S.centerEquiv p).val) :
    (S.formalIso hu ha).atPoint n p (Ideal.Quotient.mk _
      ((S.model.centerRetract (S.centerEquiv p)).pull s)) =
      Ideal.Quotient.mk _ ((S.overBase p).pull s) := by
  have hi := (S.chart_cover p.val).choose_spec
  let F := S.toModel (S.approx ha n) hi
  let R := S.model.centerRetract (S.centerEquiv p)
  have he := S.toModel_base (S.approx ha n) hi
  obtain ⟨g,hg,_⟩ := s.property
  have hv : F.pull (R.pull s) = (S.overBase p).pull s := by
    apply Subtype.ext
    rw [← F.of_representative (R.of_representative hg),
      ← (S.overBase p).of_representative hg]
    apply Filter.Germ.coe_eq.mpr
    rw [nhdsSet_singleton]
    filter_upwards [he] with x hx
    exact congrArg g hx
  exact congrArg (Ideal.Quotient.mk _) hv

end Data

end
end ANNS.ChapterIV.Suspension
