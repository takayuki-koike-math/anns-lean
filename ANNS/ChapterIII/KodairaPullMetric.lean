module

public import ANNS.ChapterIII.KodairaMetricTransfer

/-! # ANNS III.2.136. Positive metrics pull back under arbitrary holomorphic immersions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open ANNS.Projective
open scoped LinearAlgebra.Projectivization
open ProjectiveMetric ProjectiveMetric.QuotientLine
open Function
variable (L : HolBundle.Object A 1)
set_option maxHeartbeats 2100000

open Hodge Plurisubharmonic Plurisubharmonic.Strict
open scoped ContDiff ComplexOrder
variable {L} {Y : Type} [TopologicalSpace Y] {B : Atlas Y}
    {M : HolBundle.Object B 1} {F : X → Y}

namespace MetricTransfer


variable (g : A.Immersion B F) (u : (M.data.pullObject g.regular).data.Iso L.data)
    (k : M.data.Metric)

def pulled (a : M.data.Display × X) : L.data.Display :=
  send u (M.data.pullDisplay g.regular a.1 a.2)

theorem pulled_mem (a : M.data.Display × X) :
    x ∈ (pulled g u a).base ↔ x ∈ (A.chart a.2).e.source ∧ F x ∈ a.1.base := Iff.rfl

def norms : Presentation.Metric.NormData L.data (M.data.Display × X) where
  chart := pulled g u
  value a := k.lengthSq a.1 ∘ F
  cover z := by
    obtain ⟨a,ha⟩ := M.data.displays_cover (F z)
    exact ⟨(a,z),A.mem z,ha⟩
  pos a z hz := k.lengthSq_pos a.1 ((pulled_mem g u a).mp hz).2
  smooth a := by
    intro w hw
    let d := pulled g u a
    let z := d.e.symm w
    have hz : z ∈ d.base := d.from_domain hw
    have ha : F z ∈ a.1.base := ((pulled_mem g u a).mp hz).2
    have hs : B.RealCAt ∞ (k.lengthSq a.1) (F z) :=
      (realC_iff a.1.admitted (a.1.source ha)).mpr
        ((k.smooth_lengthSq a.1).contDiffAt (a.1.domain.isOpen.mem_nhds (a.1.to_domain ha)))
    have hh := (realC_iff d.admitted (d.source hz)).mp (comp_smooth hs (g.regular z))
    change ContDiffAt ℝ ∞ ((k.lengthSq a.1 ∘ F) ∘ d.e.symm) (d.e (d.e.symm w)) at hh
    rw [d.e.right_inv hw.1] at hh
    exact hh.contDiffWithinAt
  change a b z ha hb := by
    unfold pulled
    rw [send_change u _ _ ha hb,M.data.pullDisplay_entry g.regular _ _ _ _ z
      ((pulled_mem g u a).mp ha).2 ((pulled_mem g u b).mp hb).2]
    exact k.lengthSq_change a.1 b.1 ((pulled_mem g u a).mp ha).2

def metric : L.data.Metric := (norms g u k).metric

theorem weight (a : M.data.Display × X) (hx : x ∈ (pulled g u a).base) :
    (metric g u k).weight (pulled g u a) x = k.weight a.1 (F x) :=
  congrArg (fun r => -Real.log r) ((norms g u k).length a hx)

theorem positive (hk : k.IsPositive) : (metric g u k).IsPositive := by
  apply (positive_iff_displays _).mpr
  apply (Presentation.Metric.positive_iff_cover _).mpr
  intro z
  obtain ⟨a,ha⟩ := M.data.displays_cover (F z)
  let d := pulled g u (a,z)
  have hd : z ∈ d.base := ⟨A.mem z,ha⟩
  refine ⟨d,hd,?_⟩
  have hh := ((k.strict_iff_curvature a).mpr ((positive_iff_displays k).mp hk a) _ ha).comp (g z)
  unfold StrictPshAt StrictIn at *
  apply hh.congr
  filter_upwards [((A.chart z).e.tendsto_symm (A.mem z)).eventually
    (d.base.isOpen.eventually_mem hd)] with w hw
  exact congrArg (fun r : ℝ => (r : WithBot ℝ)) (weight g u k (a,z) hw).symm

end MetricTransfer

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
