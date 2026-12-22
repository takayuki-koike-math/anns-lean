module

public import ANNS.ChapterIII.KodairaProductDifference
public import ANNS.ChapterIII.KodairaShift
public import ANNS.ChapterIII.SmoothMetricExists

/-! # ANNS III.2.136. The Hermitian tensor metric of two holomorphic line bundles -/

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


open Hodge
open scoped ContDiff

variable (L M : HolBundle.Object A 1)
    (a a' : L.data.Display) (d d' : M.data.Display)


variable (h : L.data.Metric) (k : M.data.Metric)
    (r₀ : (HolBundle.Line.tensor L M).data.Metric)

theorem weight_smooth (ha : x ∈ a.base) : A.RealCAt ∞ (h.weight a) x :=
  (realC_iff a.admitted (a.source ha)).mpr
    ((h.smooth_weight a).contDiffAt (a.domain.isOpen.mem_nhds (a.to_domain ha)))

theorem correction_smooth : A.RealCOn ∞ (correction L M h k r₀) univ := by
  intro x _
  obtain ⟨u,hu⟩ := L.data.displays_cover x
  obtain ⟨v,hv⟩ := M.data.displays_cover x
  have h₁ := weight_smooth L u h hu
  have h₂ := weight_smooth M v k hv
  have h₃ := weight_smooth (HolBundle.Line.tensor L M) (combined L M u v) r₀
    (show x ∈ (combined L M u v).base from ⟨hu,hv⟩)
  unfold RealCAt RealCIn at *
  apply ((h₁.add h₂).sub h₃).congr_of_eventuallyEq
  have ht := (A.chart x).e.tendsto_symm (A.mem x)
  filter_upwards [ht.eventually (u.base.isOpen.eventually_mem hu),
    ht.eventually (v.base.isOpen.eventually_mem hv)] with z hz hz'
  exact correction_eq L M u v h k r₀ hz hz'

def productWithReference : (HolBundle.Line.tensor L M).data.Metric :=
  LineWeights.shift r₀ (correction_smooth L M h k r₀)

theorem product_weight (ha : x ∈ a.base) (hd : x ∈ d.base) :
    (productWithReference L M h k r₀).weight (combined L M a d) x = h.weight a x + k.weight d x := by
  rw [productWithReference,
    LineWeights.shift_weight r₀ _ (combined L M a d) (show x ∈ (combined L M a d).base from ⟨ha,hd⟩),
    Pi.add_apply,correction_eq L M a d h k r₀ ha hd,difference,add_sub_cancel]

def productMetric [T2Space X] [ParacompactSpace X] : (HolBundle.Line.tensor L M).data.Metric :=
  productWithReference L M h k (HolBundle.Line.tensor L M).data.metric_exists.some
end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
