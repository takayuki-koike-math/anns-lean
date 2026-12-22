module

public import ANNS.ChapterIII.MonomialLiftCenter

/-! # ANNS III.2.71–72. Restriction of a family of crossing divisors along an injection. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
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

variable {j : model Ω ⟶ R} {d : ℕ}

variable {M N : FiniteIdeal R} {P : FiniteIdeal T}
    {q : M.ideal.base} {j₀ : ι}

open SurfaceDescent
variable {O O' : Type} [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O']
    {J : Ideal O} {V : Set M.ideal.object.space}


variable {D' : σ → Set R.space}

def throughMap (D : ι → Set R.space) (f : σ ↪ ι) (x : R.space) :
    through (D ∘ f) x ↪ through D x where
  toFun j := ⟨f j.val,j.property⟩
  inj' := by
    intro j k h
    exact Subtype.ext (f.injective (congrArg (fun l : through D x => l.val) h))

theorem Boundary.reindex (b : Boundary D) (f : σ ↪ ι) : Boundary (D ∘ f) := by
  refine ⟨b.manifold,fun i => b.analytic (f i),fun x => ?_⟩
  obtain ⟨a⟩ := b.charts x
  exact ⟨⟨a.dim,a.dom,a.map,a.immersion,a.p,a.zero,a.here,(throughMap D f x).trans a.slot,
    fun i => a.plane (f i)⟩⟩

theorem CompatibleCenter.reindex (c : CompatibleCenter D Z) (f : σ ↪ ι) :
    CompatibleCenter (D ∘ f) Z := by
  intro x hx
  obtain ⟨m,n,⟨a⟩⟩ := c x hx
  exact ⟨m,n,⟨⟨a.chart,(throughMap D f x).trans a.slot,fun i => a.plane (throughMap D f x i)⟩⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
