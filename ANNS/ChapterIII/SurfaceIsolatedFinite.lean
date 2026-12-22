module

public import ANNS.ChapterIII.SurfaceIsolatedHypersurface

/-! # ANNS III.2.71–72. Only finitely many nonlinear germs over a compact part of a surface -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open Atlas.ChartModel
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {B C : Set X}
open IsLocalRing LocalCoordinates
open Branches
open Dimension Reduction
open ANNS.ChapterIII.RegularIntegration
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension
variable {K : Set R.space}

theorem singular_part_isolated (hw : Hypersurface R W) (hd : ModeledAt R x 2) :
    ∀ᶠ y in 𝓝 x, y ∈ singularPart R W → y = x := by
  by_cases hx : x ∈ singularPart R W
  · obtain ⟨p,hs,rfl⟩ := hx
    let J := vanishing R W
    have hc := (canonical (example_2_31_i hw.1) hw.2.1).2
    have he : localDim J.object p ≤ 1 :=
      (closed_germ W p).le.trans (curve_dim hw hd ((support_vanishing hw.2.1).le p.property)).le
    have hi := singular_isolated hc.1 hc.2.1 hs he
    have hf : Topology.IsEmbedding J.j := J.inclusion_closed.isEmbedding
    rw [hf.isInducing.nhds_eq_comap] at hi
    filter_upwards [eventually_comap.mp hi] with y hy
    rintro ⟨z,hz,rfl⟩
    exact congrArg J.j (hy z rfl hz)
  filter_upwards [(singularPart_closed R W).isOpen_compl.eventually_mem hx] with y hy h
  exact (hy h).elim

theorem linear_of_regular (hw : Hypersurface R W) (hx : x ∈ regularPart R W) :
    LinearAt R W x := by
  obtain ⟨a,q⟩ := of_hypersurface hw x
  refine ⟨a,q,?_⟩
  intro he
  apply Along.not_in_square hw hx
  rw [q.ideal]
  exact (Ideal.span_singleton_le_iff_mem _).mpr he

theorem nonlinear_singular (hw : Hypersurface R W) (hx : ¬ LinearAt R W x) :
    x ∈ singularPart R W := by
  rw [parts hw.2.1]
  exact ⟨Classical.byContradiction fun he => hx (LinearAt.off hw.2.1 he),
    fun he => hx (linear_of_regular hw he)⟩

theorem linear_near (hw : Hypersurface R W) (hd : x ∈ W → ModeledAt R x 2) :
    ∀ᶠ y in 𝓝 x, ¬ LinearAt R W y → y = x := by
  by_cases hx : x ∈ W
  · filter_upwards [singular_part_isolated hw (hd hx)] with y hy h
    exact hy (nonlinear_singular hw h)
  filter_upwards [(analytic_closed hw.2.1).isOpen_compl.eventually_mem hx] with y hy h
  exact (h (LinearAt.off hw.2.1 hy)).elim

theorem finite_nonlinear (hw : Hypersurface R W) (hk : IsCompact K)
    (hd : ∀ x ∈ K ∩ W, ModeledAt R x 2) :
    {y ∈ K | ¬ LinearAt R W y}.Finite := by
  obtain ⟨U,hu,hf,_⟩ := finite_marks (F := {y | ¬ LinearAt R W y}) hk
    (fun x hx => linear_near hw fun h => hd x ⟨hx,h⟩)
  exact hf.subset fun _ hz => ⟨hu hz.1,hz.2⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
