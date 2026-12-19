module

public import ANNS.ChapterIII.SwapNull

/-! # ANNS III.2.100. Transferring the weighted volume and almost everywhere finiteness on a mixed regular chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

namespace Source
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral

variable (s : Source R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)

open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable (C : Centers h a) (K : CompactExhaustion R.space)

open Bidegree
open scoped TensorProduct

variable {Ω : Opens (H n)} {r : ℕ}

open Restriction
variable (q : R.space) {U : Opens (H n)}

open Plurisubharmonic
variable (t : Source R A) (c : t.smooth.chart.atlas.Pure p)
    [Nonempty (regularPart R A)]
    (x : s.domain.space) (y : t.domain.space) {z : Model p}
    {u : H n → WithBot ℝ}

variable {D E : Set (Model p)}

def goodMass (u : H n → WithBot ℝ) (D : Set (Model p)) : Prop :=
  (∀ᵐ z ∂MeasureTheory.volume.restrict D,
    Frame.J (s.plane h a b q x z) ≠ 0 → u (s.view h a b x q z) ≠ ⊥) ∧
  IntegrableOn (fun z ↦ realValue u (s.view h a b x q z) * Frame.J (s.plane h a b q x z))
    D MeasureTheory.volume

theorem swap_mass (hs : D ⊆ s.patch h a b q x)
    (hd : IsCompact D) (he : IsCompact E) (hm : t.goodMass h a c q y u E) :
    s.goodMass h a b q x u (D ∩ s.fromBox b t c x y E) := by
  let e := s.swap b t c x y
  let Z := D ∩ s.fromBox b t c x y E
  have hz : MeasurableSet Z := hd.measurableSet.inter (s.fromBox_measurable b t c x y he)
  have hi : Z ⊆ e.source := fun _ h' ↦ h'.2.1
  have hv (w) (hw : w ∈ Z) :
      s.view h a b x q w = t.view h a c y q (e w) :=
    congrArg (a.coord q) (s.swap_commutes b t c x y (hi hw))
  constructor
  · apply (ae_restrict_iff' hz).mpr
    filter_upwards [s.ae_swap b t c x y ((ae_restrict_iff' he.measurableSet).mp hm.1)]
      with w hw
    intro hw' hn
    rw [hv w hw']
    apply hw (hi hw') hw'.2.2
    intro h₀
    exact hn ((s.swap_gram h a b q t c x y (hi hw') (hs hw'.1)).trans (by rw [h₀,mul_zero]))
  have he' : e '' Z ⊆ E := image_subset_iff.mpr fun _ hw ↦ hw.2.2
  have hd' : ∀ z ∈ Z,HasFDerivWithinAt e (fderiv ℝ e z) Z z :=
    fun _ hw ↦ (s.swap_differentiable b t c x y (hi hw)).hasFDerivAt.hasFDerivWithinAt
  have ht := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    MeasureTheory.volume hz hd' (e.injOn.mono hi) _).mp (hm.2.mono_set he')
  apply ht.congr
  filter_upwards [ae_restrict_mem hz] with w hw
  dsimp only [smul_eq_mul]
  rw [hv w hw,s.swap_gram h a b q t c x y (hi hw) (hs hw.1),
    abs_of_pos (s.swap_positive b t c x y (hi hw)),mul_left_comm]

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
