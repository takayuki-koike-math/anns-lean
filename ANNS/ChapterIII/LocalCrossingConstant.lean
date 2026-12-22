module

public import ANNS.ChapterIII.LocalCrossingDimension

/-! # ANNS III.2.71–72. Local constancy of dimension for normal crossings and resolution in bounded dimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2130000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing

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
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

open Branches Reduction
variable {A B : Finset ι} {i j : ι} {W : Set R.space}

open Separation
variable {P Q : SetGerm R x} {c : T ⟶ R} {b : S ⟶ R}

open Depth
variable {k d : ℕ} {E : σ → Set R.space}

attribute [local instance] Piece.immersion Piece.fin
variable (a : Piece E)

open Dimension
open scoped ENat

theorem constant_union (h : Boundary D) (A : Finset ι) :
    Weil.ConstantDim (unionSpace D A) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  let i := embed D A
  have he := IsLocallyConstant.eventually_eq (Weil.constant_manifold h.manifold) (i.val.base p)
  filter_upwards [he.filter_mono (i.val.base.hom.continuous.tendsto p)] with q hq
  have hd : ambient R (i.val.base q) = ambient R (i.val.base p) := congrArg natDim hq
  have eq := Nat.add_right_cancel
    ((dimension_union h q).trans (hd.trans (dimension_union h p).symm))
  rw [← cast_ambient (complex h A),← cast_ambient (complex h A) p,eq]

theorem Charts.constant (g : Charts E) : Weil.ConstantDim R := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  obtain ⟨a,p,rfl⟩ := g x
  have he : Filter.map a.enter.val.base (𝓝 p) = 𝓝 (a.enter.val.base p) :=
    a.immersion.base_open.map_nhds_eq p
  rw [← he,Filter.eventually_map]
  filter_upwards [IsLocallyConstant.eventually_eq (constant_union a.good a.parts) p] with q hq
  rw [Dimension.open_eq,Dimension.open_eq,hq]

theorem Charts.dimension_bound (g : Charts E) (h : IsComplexSpace R)
    (hd : ∀ x, localDim R x ≤ d) : Bounded R (d+1) := by
  intro x
  apply (g.local_bound h x).trans
  apply Nat.add_le_add_right
  have hx := hd x
  rw [← cast_ambient h x] at hx
  exact_mod_cast hx

theorem NC.dimension (g : NC R) (h : IsComplexSpace R) (hr : Reduced R)
    (hd : dim R ≤ d) : Desingularizes R d :=
  g.bound h hr (Charts.dimension_bound g h fun x => (local_le R x).trans hd)

theorem dimension_2_72 (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x, LocalPresentation R x) (hd : dim R ≤ d) : Desingularizes R d :=
  ((nc_iff h hr).mpr g).dimension h hr hd

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing
