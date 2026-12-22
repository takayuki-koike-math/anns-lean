module

public import ANNS.ChapterIII.DivisorGlobalLog

/-! # ANNS III.2.139–140. Independence of the auxiliary smooth metric as an equality of closed currents -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.DivisorMetric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open AnalyticGeometry AnalyticGeometry.Integration.Lelong
open Plurisubharmonic Plurisubharmonic.Poles Plurisubharmonic.Representation
open MeasureTheory
open scoped ContDiff Manifold ComplexOrder ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
variable {n : ℕ} {Ω : Opens (H n)} {f : H n → ℂ}

open HolBundle HolBundle.Presentation
open KodairaEmbedding (Global ev evalFrame eval_good eval_zero_iff)
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {L : HolBundle.Object A 1}
    (s : Global L) (h : L.data.Metric) (a b : L.data.Display) {x : X}

open Cartier Cartier.Twist Fractions
open Descent.Frame (sec resM)
variable {J E F : Cartier.Divisor A.object} {U : Opens X}

variable (hE : Effective E) (hF : Effective F) (eq : E / F = J)


open PairFrame
variable (hD : (bundle A J).data.Metric) (u : PairFrame E F)

variable [T2Space X] [SecondCountableTopology X]

theorem signed_equivalent (k : (bundle A J).data.Metric) :
    (signedMetric hE hF eq hD).Equivalent (signedMetric hE hF eq k) := by
  intro d
  apply ae_from_local
  intro z hz
  let v := PairFrame.atPoint E F (d.e.symm z)
  let w := inFrame eq v d.chart d.admitted
  have hw : z ∈ w.domain := ⟨hz.1,d.source hz.2,at_mem _ _ _⟩
  let W : Opens (H d.dim) := w.domain
  have ho : IsOpen ((W : Set (H d.dim)) ∩ d.domain) := W.isOpen.inter d.domain.isOpen
  refine ⟨_,ho.mem_nhds (show z ∈ (W : Set (H d.dim)) ∩ d.domain from ⟨hw,hz⟩),?_⟩
  have he := (signed_weight hE hF eq hD v d.chart d.admitted).trans
    (signed_weight hE hF eq k v d.chart d.admitted).symm
  have hi : ae (volume.restrict ((W : Set (H d.dim)) ∩ d.domain)) ≤
      ae (volume.restrict (W : Set (H d.dim))) :=
    ae_mono (Measure.restrict_mono inter_subset_left le_rfl)
  filter_upwards [ae_restrict_mem ho.measurableSet,
    he.filter_mono hi] with y hy heq
  change (signedMetric hE hF eq hD).weight d (d.e.symm y) =
    (signedMetric hE hF eq k).weight d (d.e.symm y)
  have h₁ : d.e.symm y ∈ w.base := w.from_domain hy.1
  have h₂ := d.from_domain hy.2
  rw [SingularMetric.weight_change _ w d h₁ h₂,SingularMetric.weight_change _ w d h₁ h₂]
  exact sub_left_inj.mpr heq

variable (D : Weil.Divisor A.object) (g g' : (divisorBundle D).data.Metric)

theorem metricD_equiv : (metricD D g).Equivalent (metricD D g') :=
  signed_equivalent _ _ _ g g'

theorem currentD_eq : currentD D g = currentD D g' :=
  singularChern_eq (metricD_equiv D g g')

def intrinsicD : CurrentDR.Closed (divisorBundle D).data 2 :=
  currentD D (divisorBundle D).data.metric_exists_countable.some

theorem intrinsicD_eq : intrinsicD D = currentD D g := currentD_eq D _ g


end ANNS.ChapterIII.ComplexGeometry.DivisorMetric
