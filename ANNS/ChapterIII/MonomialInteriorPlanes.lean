module

public import ANNS.ChapterIII.MarkedEmbeddingPolar

/-! # ANNS III.2.71–72. Recovering individual hypersurfaces in a coordinate union. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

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

variable {R' : LocRingSpC} {p : Ω} {a : Form R Z x m (n+1)}

attribute [local instance] Panel.immersion
variable {W : Set R.space} {i : ι} {k : ℕ}

open Marked Marked.Divisorial
variable {E : σ → Set R.space} {p₀ : Ω} {s₀ : Finset (Fin m)}
    {f : model Ω ⟶ R}
attribute [local instance] Patch.immersion

theorem Boundary.different (b : Boundary D) (j k : through D x)
    (e : ∀ᶠ y in 𝓝 x, y ∈ D j.val → y ∈ D k.val) : j = k := by
  obtain ⟨a⟩ := b.charts x
  have t : Tendsto a.map.val.base (𝓝 a.p) (𝓝 x) := by
    rw [show 𝓝 x = 𝓝 (a.map.val.base a.p) from congrArg nhds a.here.symm]
    exact a.map.val.base.hom.continuous.continuousAt
  obtain ⟨U,u,v,h⟩ := mem_nhds_iff.mp (t.eventually e)
  obtain ⟨q,hq,hz,g⟩ := move_one a.p v h (a.slot k)
  apply a.slot.injective
  by_contra hn
  have y : a.map.val.base q ∈ D j.val :=
    (a.on j.property q).mpr ((g _ hn).trans (congrFun a.zero _))
  exact hz ((a.on k.property q).mp (u hq y))

theorem hypersurface_slot [LocallyRingedSpace.IsOpenImmersion f.val]
    (g : IsComplexManifold R) (a : Smooth R W) (d : PureCodim R W 1)
    (hx : f.val.base p₀ ∈ W)
    (u : ∀ᶠ q in 𝓝 p₀, f.val.base q ∈ W → ∃ j ∈ s₀, q.val j = p₀.val j) :
    ∃ j ∈ s₀, ∀ᶠ q in 𝓝 p₀, f.val.base q ∈ W ↔ q.val j = p₀.val j := by
  have b := OpenRestriction.smooth (b := f) a
  obtain ⟨k,w⟩ := b.2 _ hx
  have v : Modules.Invertible (vanishing (model Ω) (f.val.base ⁻¹' W)).asModule := by
    rw [← IdentityGluing.vanishing_pull]
    exact invertible_pull f (invertible_hypersurface ⟨g,a.1,d⟩)
  obtain ⟨j,hj,e⟩ := plane_equation (B₀ := f.val.base ⁻¹' W) p₀ s₀ u w v
  exact ⟨j,hj,plane_near p₀ j b.1 e⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
