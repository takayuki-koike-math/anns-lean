module

public import ANNS.ChapterIII.RegularRemoval
public import ANNS.ChapterIII.RegularCutoffIntegral

/-! # ANNS III.2.96. The boundary at the singular set vanishes in all dimensions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3970000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open ANNS.ChapterIII ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules
open ComplexGeometry.AnalyticGeometry
open LocalCoordinates
open ComplexGeometry.AnalyticGeometry.Integration
open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat
variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k p q : ℕ}
    {A B : Set R.space} {D : Opens (H n)}
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral
open ManifoldSimplexCurrents ManifoldExteriorDerivative
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (Centers Form Test basis localForm)
variable (s : Param R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)
    (C : Centers h a) (K : CompactExhaustion R.space)
open Bidegree Bidegree.Frame Metric
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (field carrier)
variable {ι : Type} (t : ι → s.domain.space) {u : ι → s.domain.space → ℝ}
open scoped ComplexOrder BoundedContinuousFunction
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source
  (atPoint HasType PureCurrent PositiveCurrent Weak Strong supportedOn compactSupport
    SmoothScalar mulTest MeasureCoefficients Closed)
variable (ha : AnalyticSubset R A) (hp : ∀ z, localDim (subspace R A) z = p)

namespace Param

section PositiveDimension

variable (b : s.smooth.chart.atlas.Pure p.succ)
    (hp : ∀ z, localDim (subspace R A) z = p.succ)

theorem removes_buffered (Z : Zone h a A p.succ) {D : Set R.space} (hd : Z.Buffered D) :
    Removes (k := prior p) h a C K (s.current h a b C K ha hp) (D ∩ singularPart R A) := by
  intro f ε hε
  obtain ⟨N,hn,he⟩ := s.cutoff_integral h a C K ha b hp Z f
  have hN : 0 < N+1 := by positivity
  obtain ⟨I,B,hc,hb⟩ := hd.cover ha hp (div_pos hε hN)
  refine ⟨f - B.trim C K f,?_,?_,?_⟩
  · intro y hy
    rw [field_sub,Zone.Balls.trim,field_mul,hy]
    ext v
    change (0:ℂ) - B.cutoff y • (0:ℂ) = 0
    rw [smul_zero,sub_zero]
  · intro y hy
    filter_upwards [B.cutoff_near hc hy] with x hx
    rw [field_sub,Zone.Balls.trim,field_mul,hx,one_smul,sub_self]
  rw [differential_sub,map_sub,sub_sub_cancel]
  apply (he I B).trans_lt
  have hs : 0 ≤ ∑ i, B.radius i ^ (p*2+1) :=
    Finset.sum_nonneg fun i _ => pow_nonneg (B.pos i).le _
  rw [lt_div_iff₀ hN,mul_comm] at hb
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hs).trans_lt hb

theorem removes_compact (D : Compacts R.space) :
    Removes (k := prior p) h a C K (s.current h a b C K ha hp)
      ((D : Set R.space) ∩ singularPart R A) := by
  apply Removes.compact (D.isCompact.inter_right (singularPart_closed R A))
  intro x hx
  have hx' : x ∈ A := ((parts ha).le hx.2).1
  obtain ⟨Z,L,hl,⟨hd⟩⟩ := buffered_at h a ha hp hx'
  exact ⟨L ∩ singularPart R A,inter_mem (mem_nhdsWithin_of_mem_nhds hl)
    (mem_of_superset self_mem_nhdsWithin inter_subset_right),
      s.removes_buffered h a C K ha b hp Z hd⟩

theorem stokes (f : Test h a C K (prior p)) :
    s.current h a b C K ha hp (differential h a C K f) = 0 :=
  boundary_zero h a C K (s.removes_compact h a C K ha b hp) (s.stokes_away h a C K ha b hp) f

end PositiveDimension

theorem current_closed : Closed h a C K (p*2) (s.current h a b C K ha hp) := by
  cases p with
  | zero => exact True.intro
  | succ p => exact closed_of_zero h a C K (k := prior p) (s.stokes h a C K ha b hp)

end Param

end ANNS.ChapterIII.RegularIntegration


