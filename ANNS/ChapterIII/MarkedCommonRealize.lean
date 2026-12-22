module

public import ANNS.ChapterIII.MarkedCommonChange

/-! # ANNS III.2.71–72. An analytic change matching shared equations and preserving all resolution data. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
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

variable {V₁ : Opens M.ideal.object.space}

variable {K₀ : Set R.space} {d₀ : ℕ}

variable {F G₀ : List (FiniteIdeal R)}

variable {t : Route q k}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}
variable {φ ψ χ : T ⟶ R} {Q Q' : Ideal (LocalRing T y)}
open Branches Monomial.Parameters
variable {X₀ : Type} [TopologicalSpace X₀] {M₀ : Atlas X₀} {p₀ : X₀}
    {Ω₀ : Opens (H (n+1))} {o : Ω₀}
    {s₀ t₀ : Fin (n+1) → LocalRing R x}

variable {a₀ : model Ω ⟶ R} {p₁ p₂ : Ω}

variable {O : Type} [CommRing O] [IsLocalRing O] {J₀ : Ideal O} {z₀ : O}
    {U₁ : Set R.space}

attribute [local instance] Matching.lOpen Matching.rOpen

theorem SharedParameters.change [Finite ι] (c : SharedParameters ℱ M H₁ x)
    (b : Boundary ℱ) (u : M ≤ A.derived h n) (v : H₁ ≤ A.derived h n) :
    Nonempty (EquationChange (A.homogenize h n) ((A.homogenize h n).coefficient h n)
      (A.derived h n) M H₁ ℱ x) := by
  obtain ⟨f⟩ := match_parameters h c.dim c.lgen c.rgen
  have z := c.difference u v
  have t := f.simultaneous b c.old c.lgen A n z c.slot c.leq c.req
  have e := f.congruent h c.lgen _ z
  have w := e.propagate h (OpenRestriction.manifold f.left h)
  obtain ⟨W,a,k,p⟩ := mem_nhds_iff.mp (t.and w)
  let U : Opens f.space.space := ⟨W,k⟩
  let i := inclusion f.space U
  have inW : range i.val.base ⊆ W := by
    rintro _ ⟨q,rfl⟩
    exact q.property
  have l : LocallyRingedSpace.IsOpenImmersion (i ≫ f.left).val :=
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (i.val ≫ f.left.val))
  have r : LocallyRingedSpace.IsOpenImmersion (i ≫ f.right).val :=
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (i.val ≫ f.right.val))
  have s := equal_on_chart f.left f.right i (A.homogenize h n) (A.homogenize h n)
    (fun _ hy => (a (inW hy)).1.1)
  obtain ⟨d,o⟩ := A.transport_data h n s
  refine ⟨⟨f.space.restrict U,i ≫ f.left,i ≫ f.right,⟨f.center,p⟩,l,r,
    f.lPoint,f.rPoint,s,o,d,equal_on_chart _ _ _ _ _ (fun _ hy => (a (inW hy)).1.2.1),
    labels_on_chart _ _ _ b (fun _ hy => (a (inW hy)).1.2.2),?_⟩⟩
  rw [FiniteIdeal.pull_comp]
  exact AgreeOn.of_image i fun _ hy => (a (inW hy)).2

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
