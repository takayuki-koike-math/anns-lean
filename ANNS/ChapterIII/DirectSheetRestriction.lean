module

public import ANNS.ChapterIII.SeriesOnSheet
public import ANNS.ChapterIII.DirectSingularWedge
public import ANNS.ChapterIII.InducedL1Convergence

/-! # ANNS III.2.100. The usual restriction at every regular point, with no proper model. -/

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

namespace Direct

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)

open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable (C : Centers h a) (K : CompactExhaustion R.space)

open Bidegree
open scoped TensorProduct

variable {Ω : Opens (H n)} {r : ℕ}

open Restriction
variable (q : R.space) {U : Opens (H n)}

open Plurisubharmonic Plurisubharmonic.PotentialCurrent
variable (T₀ : StrongDual ℂ (Test h a C K (p*2))) {u v : H n → WithBot ℝ}
    {G : ℕ → H n → ℝ} {S S' : Bidegree.Field (Current Ω) n}

open ANNS.ChapterIII.Jacobian
variable {h a C K q T₀} {q' : R.space} {D V : Opens (H n)} {Q Q' : Series p n}
    {T : Field (Current D) n}

/-- The ordinary pullback current, integrated on the smooth locus, with
the factor from the real and complex volume conventions made explicit. -/
def RegularAt (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (A : Set R.space) (p : ℕ) (q : R.space) (Ω : Opens (H n))
    (u : H n → WithBot ℝ) (S : Field (Current Ω) n) (x : R.space) : Prop :=
  ∃ (ha : AnalyticSubset R A) (hd : ∀ z,localDim (subspace R A) z = p),
    let s := RegularIntegration.regularParam (example_2_31_i h) ha
    let b := RegularIntegration.regular_pure (example_2_31_i h) ha hd
    ∃ (y : s.domain.space) (V D : Opens (H n)) (hh : s.SheetChart h a b q y V)
      (hi : D ≤ Ω) (W : Window h a q D V),a.coord q x ∈ D ∧ V ≤ Ω ∧
      ∃! T : Field (Current (s.parameterDomain h a b q y V)) p,
        PotentialCurrent.Pull (s.viewC h a b y q) (PotentialCurrent.current V u) T ∧
        ∀ η,action D (PotentialCurrent.restrict hi S) η =
          (2:ℂ)^p * action (s.parameterDomain h a b q y V) T
            (hh.proper.pullTest (Restriction.push (W.inner.trans W.outer) η))

theorem regular_2_100 (ht : IsIntegral h a C K A p T₀)
    (hs : IsWedge h a C K q T₀ U Ω u S)
    (hu : Potential Ω u) (hm : IntegrableAlong h a A p q Ω u)
    (hx : x ∈ regularPart R A) (hq : x ∈ (a.coord q).source) (hz : a.coord q x ∈ Ω) :
    RegularAt h a A p q Ω u S x := by
  obtain ⟨ha,hd,hg⟩ := hm
  refine ⟨ha,hd,?_⟩
  obtain ⟨y,V,hv,hj,hh',hpot⟩ := hg.regular_chart
    (RegularIntegration.Param.immersed_regular h ha) hu.psh hx hq hz
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (V.isOpen.mem_nhds hv)
  let D : Opens (H n) := ⟨Metric.ball (a.coord q x) r,Metric.isOpen_ball⟩
  let W : Window h a q D V :=
    ⟨_,isCompact_closedBall _ _,Metric.ball_subset_closedBall,he,he.trans hh'.target⟩
  have hi : D ≤ Ω := (W.inner.trans W.outer).trans hj
  exact ⟨y,V,D,hh',hi,W,Metric.mem_ball_self hr,hj,
    (hs.mono hi).usual ha hd (ht.toRegular.eq_integral ha hd) hh' W (hu.mono hj) hpot⟩

end Direct

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
