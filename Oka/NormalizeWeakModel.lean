module

public import Oka.NormalizeWeakRing

/-! Identify intrinsic weak germs with the bounded germs used in the third coherence theorem. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]

variable [FiniteDimensional ℂ V] (m : Model A Z u v p)

theorem regular_smooth {z : V} {F : V → ℂ} (hz : z ∈ Third.smooth Z) :
    FiniteMap.Regular Z F z ↔ FiniteMap.Regular (Third.smooth Z) F z := by
  constructor
  · rintro ⟨g,hg,e⟩
    exact ⟨g,hg,e.mono fun _ t h => t h.1⟩
  rintro ⟨g,hg,e⟩
  exact ⟨g,hg,(e.and (Third.smooth_near hz)).mono fun _ a h => a.1 (a.2 h)⟩

include m

theorem Model.to_reg : Tendsto u (𝓝[reg A] p) (𝓝[Third.smooth Z] (u p)) :=
  tendsto_nhdsWithin_iff.mpr ⟨m.atPoint.cont.mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_iff.mpr (m.near.mono fun _ e => e.reg_iff.mp)⟩

theorem Model.from_reg : Tendsto v (𝓝[Third.smooth Z] (u p)) (𝓝[reg A] p) := by
  have j : 𝓝[Third.smooth Z] (u p) ≤ 𝓝[Z] (u p) :=
    nhdsWithin_mono _ (fun _ h => h.1)
  refine tendsto_nhdsWithin_iff.mpr ⟨m.atPoint.back.mono_left j,?_⟩
  filter_upwards [(m.atPoint.back.eventually m.near).filter_mono j,
    m.atPoint.right.filter_mono j,self_mem_nhdsWithin] with z n e hz
  exact n.reg_iff.mpr (e.symm ▸ hz)

theorem Model.weak_iff :
    Weak A p f ↔ Third.WeakGerm (Third.smooth Z) (u p) (f ∘ v) := by
  constructor
  · rintro ⟨C,hC,t⟩
    refine ⟨C,hC,?_⟩
    have i : 𝓝[Third.smooth Z] (u p) ≤ 𝓝[Z] (u p) :=
      nhdsWithin_mono _ (fun _ h => h.1)
    apply eventually_nhdsWithin_iff.mp
    filter_upwards [m.from_reg.eventually (eventually_nhdsWithin_iff.mpr t),
      (m.atPoint.back.eventually m.near).filter_mono i,
      m.atPoint.right.filter_mono i,self_mem_nhdsWithin] with z hz n e hreg
    exact ⟨(regular_smooth hreg).mp (e ▸ n.regular_iff.mp hz.1),hz.2⟩
  rintro ⟨C,hC,t⟩
  refine ⟨C,hC,eventually_nhdsWithin_iff.mp ?_⟩
  filter_upwards [m.to_reg.eventually (eventually_nhdsWithin_iff.mpr t),
    m.near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy n hreg
  refine ⟨n.regular_iff.mpr ((regular_smooth (n.reg_iff.mp hreg)).mpr hy.1),?_⟩
  simpa only [Function.comp_apply,n.atPoint.left] using hy.2

theorem Model.weak_coord {G : V → ℂ}
    (h : Third.WeakGerm (Third.smooth Z) (u p) G) : Weak A p (G ∘ u) := by
  apply m.weak_iff.mpr
  apply h.congr
  filter_upwards [eventually_nhdsWithin_iff.mp m.atPoint.right] with z e hz
  simp only [Function.comp_apply,e hz.1]
end Oka.Grauert.Normalize
