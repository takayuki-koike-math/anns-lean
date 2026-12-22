module

public import ANNSUedaBridge.ExactSuspension
public import ANNSUeda.Suspension.AnnularPlaques

/-! # ANNS IV.7 and V.4.6. The analytic input and marked outcome in the coordinates of (309). -/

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
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterV


open ANNS.AlgebraicTopology ANNS.ChapterIII.EllipticVariation
open ANNS.ChapterII.ContinuousAtlas
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- Input-output version, independent of a choice of local inverse of f. -/
structure Marked (S : Data) (a : ℂ) (f : ℂ → ℂ) : Prop where
  ratio : S.annularRatio = a
  fiber : ⇑S.f = f
  retract : LeftInverse S.down S.zeroSection
  first : S.marking (loopClass S.first) = .ofAdd (1,0)
  second : S.marking (loopClass S.second) = .ofAdd (0,1)
  transport₁ : S.Holonomy S.first id
  transport₂ : S.Holonomy S.second f
  vanishes : chern (X := TopCat.of S.center) S.normalCoordinates = 0
  compact_leaf : ∀ x ∈ S.center,S.leaf x = S.center
  annuli : ∀ᶠ ε : ℝ in 𝓝[>] 0,S.Narrow ε

theorem suspension_309 {a : ℂ} (ha : 1 < ‖a‖) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hz : f 0 = 0) (hd : deriv f 0 ≠ 0) :
    ∃ S : Data,Marked S a f := by
  obtain ⟨G,rfl⟩ := Germ.represents hf hz hd
  let S : Data := ⟨logarithm a,log_height ha,G⟩
  exact ⟨S,cyl_log (norm_pos_iff.mp (lt_trans zero_lt_one ha)),rfl,S.down_zero,S.marking_first,
    S.marking_second,S.holonomy_first,S.holonomy_second,S.normal_chern,
    fun _ => S.center_leaf,S.narrow_small⟩

theorem suspension_309_finite {a : ℂ} (ha : 1 < ‖a‖) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hz : f 0 = 0) {q : ℕ} (hq : 0 < q)
    (hd : deriv f 0 ^ q = 1) (hn : ¬ f^[q] =ᶠ[𝓝 0] id) :
    ∃ S : Data, Marked S a f ∧ exponent S.smooth S.compact = orderOf (deriv f 0) ∧
      NormalPower S.smooth S.compact q ∧ ∃! n,S.UedaAt n := by
  have hd' : deriv f 0 ≠ 0 := by
    intro h
    rw [h,zero_pow hq.ne'] at hd
    exact zero_ne_one hd
  obtain ⟨S,h⟩ := suspension_309 ha hf hz hd'
  have he : S.μ ^ q = 1 := by change deriv S.f 0 ^ q = 1; rwa [h.fiber]
  have hy : ¬ (⇑S.f)^[q] =ᶠ[𝓝 0] id := by rwa [h.fiber]
  refine ⟨S,h,?_,S.ueda_of_iterate hq he hy⟩
  rw [S.exponent_eq (S.root_unit hq he)]
  exact congrArg (fun g : ℂ → ℂ => orderOf (deriv g 0)) h.fiber

end
end ANNS.ChapterIV.Suspension
