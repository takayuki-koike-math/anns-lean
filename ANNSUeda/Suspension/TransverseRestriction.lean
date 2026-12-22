module

public import ANNSUeda.Suspension.ConjugacyDescent

/-! # ANNS IV.7. A fibre germ extracted from an arbitrary foliated neighbourhood map. -/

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

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}
variable {T : Data} {F : S.Surface → T.Surface} {h k : ℂ → ℂ}

theorem any_plaques {x : S.Surface} (b : S.Over T F) (hx : x ∈ S.center)
    {a d : ℂ} (ha : x ∈ (S.chart a).source) (hd : F x ∈ (T.chart d).source) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ v ∈ U, S.wcoord a y = S.wcoord a v →
      T.wcoord d (F y) = T.wcoord d (F v) := by
  obtain ⟨i,j,hi,hj,U,hU,hu⟩ := b.plaques _ hx
  let l := S.change (S.chart a x) (S.chart i x)
  let r := T.change (T.chart j (F x)) (T.chart d (F x))
  refine ⟨U ∩ {y | S.wcoord i y = l (S.wcoord a y)} ∩
    {y | T.wcoord d (F y) = r (T.wcoord j (F y))},
    inter_mem (inter_mem hU (S.transverse hi ha)) ((b.hol _ hx).continuousAt.eventually
      (T.transverse hd hj)),?_⟩
  intro y hy v hv he
  have hl := hy.1.2.trans ((congrArg l he).trans hv.1.2.symm)
  exact hy.2.trans ((congrArg r (hu y hy.1.1 v hv.1.1 hl)).trans hv.2.symm)

def restrictFiber (T : Data) (F : S.Surface → T.Surface) (z w : ℂ) :=
  T.wcoord z (F (S.point (z,w)))

theorem on_zero (e : S.τ = T.τ) (b : S.Over T F) (hz : z ∈ S.strip) :
    F (S.point (z,0)) = T.point (z,0) := by
  rw [S.zero_eq T e hz,S.point_zero hz,b.fixes]

theorem fiber_fixed (e : S.τ = T.τ) (b : S.Over T F) (hz : z ∈ S.strip) :
    S.restrictFiber T F z 0 = 0 := by
  rw [restrictFiber,S.on_zero e b hz]
  exact T.wcoord_point (T.box_self (T.middle (S.strip_eq T e ▸ hz : z ∈ T.strip)))

theorem fiber_analytic (e : S.τ = T.τ) (b : S.Over T F) (hz : z ∈ S.strip) :
    AnalyticAt ℂ (S.restrictFiber T F z) 0 := by
  have hc := (S.point_center (S.middle hz)).mpr rfl
  have hp : F (S.point (z,0)) ∈ (T.chart z).source := by
    rw [S.on_zero e b hz]
    exact T.point_source (S.strip_eq T e ▸ hz)
  have hf := (T.wcoord_hol z).contMDiffAt ((T.chart z).open_source.mem_nhds hp)
  have ht := (hf.comp _ (b.hol _ hc)).comp _ (S.point_hol (S.middle hz))
  have h1 : ContDiffAt ℂ ∞ (fun w : ℂ => (z,w)) 0 := contDiffAt_const.prodMk contDiffAt_id
  have h2 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (S.restrictFiber T F z) 0 :=
    ht.comp (f := fun w : ℂ => (z,w)) 0 h1.contMDiffAt
  have hc1 : ContDiffAt ℂ 1 (S.restrictFiber T F z) 0 :=
    (contMDiffAt_iff_contDiffAt.mp h2).of_le (by simp)
  exact DifferentiableOn.analyticAt (s := {w | ContDiffAt ℂ 1 (S.restrictFiber T F z) w})
    (fun _ hw => ((show ContDiffAt ℂ 1 (S.restrictFiber T F z) _ from hw).differentiableAt (by simp)).differentiableWithinAt)
    (hc1.eventually (by simp))

end Data

end
end ANNS.ChapterIV.Suspension
