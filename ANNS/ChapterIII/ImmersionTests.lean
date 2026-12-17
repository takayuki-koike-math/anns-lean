module

public import ANNS.ChapterIII.HolomorphicImmersion
public import ANNS.ChapterIII.ImmersionJacobian

/-! # ANNS III.2.9. Equivalent tests in any pair of coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

open Function Topology

variable {a : Chart X} {b : Chart Y}

open Jacobian

theorem rank_test (hf : A.RegularAt B F x)
    (ha : A.Admits a) (hb : B.Admits b) (hx : x ∈ a.e.source) (hy : F x ∈ b.e.source) :
    A.ImmersionAt B F x ↔ (hol (a.coord b F) (a.e x)).rank = a.dim :=
  (immersionAt_iff hf ha hb hx hy).trans (rank_iff _).symm

theorem type10_test (hf : A.RegularAt B F x)
    (ha : A.Admits a) (hb : B.Admits b) (hx : x ∈ a.e.source) (hy : F x ∈ b.e.source) :
    A.ImmersionAt B F x ↔ InjOn (complexified (a.coord b F) (a.e x)) (T10 a.dim) :=
  (rank_test hf ha hb hx hy).trans
    ((coordinates ha hb hx hy).mp hf).type10_iff_rank.symm

theorem definition_2_9 (hf : A.Regular B F) :
    A.Immersion B F ↔ ∀ x,
      (hol ((A.chart x).coord (B.chart (F x)) F) ((A.chart x).e x)).rank = (A.chart x).dim :=
  forall_congr' fun x ↦ rank_test (hf x) (A.admits_chart _) (B.admits_chart _) (A.mem _) (B.mem _)

theorem ImmersionAt.congr {K : X → Y} (hf : A.ImmersionAt B F x) (he : F =ᶠ[𝓝 x] K) :
    A.ImmersionAt B K x := by
  refine ⟨hf.1.congr he,?_⟩
  rw [← Chart.deriv_congr (A.mem x) he,← he.eq_of_nhds]
  exact hf.2

theorem RegularAt.eventually (hf : A.RegularAt B F x) :
    ∀ᶠ y in 𝓝 x, A.RegularAt B F y := by
  let b := B.chart (F x)
  have hc : A.Good (b.e ∘ F) x := (good_chart (B.admits_chart _) (B.mem _)).comp hf
  have hu : ∀ᶠ y in 𝓝 x, F y ∈ b.e.source :=
    hf.1.eventually (b.e.open_source.eventually_mem (B.mem _))
  filter_upwards [hc.near,eventually_eventually_nhds.mpr hu] with y ha hy
  have hy' := hy.self_of_nhds
  apply (regularAt_iff (B.admits_chart (F x)) hy').mpr
  refine ⟨?_,good_pi.mp ha⟩
  apply ((b.e.continuousAt_symm (b.e.map_source hy')).comp (f := b.e ∘ F) ha.continuousAt).congr_of_eventuallyEq
  exact hy.mono fun _ hz ↦ (b.e.left_inv hz).symm

theorem ImmersionAt.eventually (hf : A.ImmersionAt B F x) :
    ∀ᶠ y in 𝓝 x, A.ImmersionAt B F y := by
  obtain ⟨g,hg,he⟩ := hf.retraction
  filter_upwards [hf.1.eventually,hf.1.1.eventually hg.eventually,
    eventually_eventually_nhds.mpr he] with y hr hy hv
  exact (left_inverse_iff hr).mpr ⟨g,hy,hv⟩

end Atlas

end ANNS.ChapterIII.ComplexGeometry
