module

public import ANNS.ChapterIII.MarkedSurfaceUnion
public import ANNS.ChapterIII.SurfaceBoundaryPair

/-! # ANNS III.2.71–72. Isolated intersection on the smooth member after common components were removed -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
variable {W₀ Z₀ : Set R.space} {A' : FiniteIdeal R}
attribute [local instance] Patch.immersion
open Dimension
variable {δ : Dimension.Value}
variable {g : IsComplexManifold R} {l : ℕ}
open PointPrincipal
open Components

variable {F₀ : Set R.space} {W' : Set M.ideal.object.space}

open SurfaceDescent.Curve
variable {P₀ : Set R.space}

theorem separate_dense (M : FiniteIdeal R)
    (v : M.ideal.support ⊆ closure (M.ideal.support \ Z)) :
    Dense (M.ideal.inclusionMap.val.base ⁻¹' Z)ᶜ := by
  intro p
  rw [M.ideal.presentation.closed.isEmbedding.closure_eq_preimage_closure_image,inclusion_off]
  exact v (M.ideal.inclusion_range.le (mem_range_self p))

theorem SimpleEquation.meet (g : IsComplexManifold R) (w : SimpleEquation M)
    (hd : ∀ x, localDim R x ≤ 2) (z : AnalyticSubset R Z)
    (v : M.ideal.support ⊆ closure (M.ideal.support \ Z)) (hx : x ∈ M.ideal.support ∩ Z) :
    ModeledAt R x 2 ∧ IsolatedMeet R M.ideal.support Z x := by
  let j := M.ideal.inclusionMap
  let B := j.val.base ⁻¹' Z
  let p : M.ideal.object.space := ⟨x,hx.1⟩
  have t := w.manifold g
  have d : ∀ y, localDim M.ideal.object y ≤ 1 := by
    simpa using w.dim_le g (d := 1) (by simpa using hd)
  have h := separate_dense M v
  constructor
  · obtain ⟨k,hk⟩ := (w.divisor_at g hx.1).1
    obtain ⟨m,hm⟩ := point_dimension t h (x := p) hx.2
    have r : t.chart.dimension p = k := t.chart.dimension_iff.mpr (w.dim g p hk.1)
    have s := d p
    rw [local_modeled t.chart,r] at s
    have u : k ≤ 1 := by exact_mod_cast s
    rw [show k = 1 by omega] at hk
    exact hk.1
  have hd' : _root_.IsDiscrete B :=
    (Curve.thin (example_2_31_i t) d (analytic_preimage z j) h).1
  obtain ⟨U,hu,e⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd' p hx.2
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hu
  have m : x ∈ V := (e.ge (mem_singleton p)).1
  apply (SurfaceDescent.Curve.isolated_iff (example_2_31_i g) (w.smooth g).1 z).mpr
  filter_upwards [hV.mem_nhds m] with y hy
  rintro ⟨hy₁,hy₂⟩
  let q : M.ideal.object.space := ⟨y,hy₁⟩
  have he : q = p := e.le ⟨hy,hy₂⟩
  exact congrArg Subtype.val he

theorem SimpleEquation.pair (g : IsComplexManifold R) (w : SimpleEquation M)
    (hd : ∀ x, localDim R x ≤ 2) (z : Simple R Z) (hc : IsCompact K)
    (v : M.ideal.support ⊆ closure (M.ideal.support \ Z)) :
    SurfacePair R M.ideal.support Z (K ∩ (M.ideal.support ∩ Z)) := by
  have a := (w.simple g).1.1
  have u := z.1.1.2.1
  refine ⟨a,z,hc.inter_right (M.ideal.closed.inter (analytic_closed u)),
    fun _ hx => (w.meet g hd u v hx.2).1,?_,fun _ hx => (w.meet g hd u v hx.2).2⟩
  intro x hx
  exact linear_of_regular a (SmoothLocus.regularPart_iff.mpr ((w.smooth g).2 x hx.2.1))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
