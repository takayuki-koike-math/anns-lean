module

public import ANNS.ChapterIII.MarkedTransportStalk

/-! # ANNS III.2.71–72. Infinitesimal agreement of two morphisms with the same image point. -/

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

variable {t : Route q k} {H : FiniteIdeal L}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}
variable {φ ψ χ : T ⟶ R} {Q Q' : Ideal (LocalRing T y)}

/-- The maps agree at the point and induce the same map into the specified quotient stalk. -/
structure CongruentAt (φ ψ : T ⟶ R) (y : T.space) (Q : Ideal (LocalRing T y)) : Prop where
  point : φ.val.base y = ψ.val.base y
  diff : ∀ {x : R.space} (a : φ.val.base y = x) (b : ψ.val.base y = x)
    (z : LocalRing R x), pointMap φ y a z - pointMap ψ y b z ∈ Q

namespace CongruentAt

theorem of_diff (a : φ.val.base y = x) (b : ψ.val.base y = x)
    (e : ∀ z, pointMap φ y a z - pointMap ψ y b z ∈ Q) :
    CongruentAt φ ψ y Q := by
  refine ⟨a.trans b.symm,?_⟩
  rintro _ rfl _
  subst x
  exact e

theorem refl (φ : T ⟶ R) (y : T.space) (Q : Ideal (LocalRing T y)) :
    CongruentAt φ φ y Q :=
  ⟨rfl,fun _ _ z => by rw [sub_self]; exact Q.zero_mem⟩

theorem symm (e : CongruentAt φ ψ y Q) : CongruentAt ψ φ y Q := by
  refine ⟨e.point.symm,fun {x} a b z => ?_⟩
  simpa only [neg_sub] using Q.neg_mem (e.diff b a z)

theorem trans (e : CongruentAt φ ψ y Q) (d : CongruentAt ψ χ y Q) :
    CongruentAt φ χ y Q := by
  refine ⟨e.point.trans d.point,fun {x} a b z => ?_⟩
  have w := e.point.symm.trans a
  simpa only [sub_add_sub_cancel] using Q.add_mem (e.diff a w z) (d.diff w b z)

theorem mono (e : CongruentAt φ ψ y Q) (v : Q ≤ Q') :
    CongruentAt φ ψ y Q' :=
  ⟨e.point,fun a b z => v (e.diff a b z)⟩

theorem precomp (e : CongruentAt φ ψ y Q) (ρ : S ⟶ T) (z : S.space)
    (a : ρ.val.base z = y) :
    CongruentAt (ρ ≫ φ) (ρ ≫ ψ) z (Ideal.map (pointMap ρ z a) Q) := by
  apply of_diff (φ := ρ ≫ φ) (ψ := ρ ≫ ψ) (y := z) ((congrArg φ.val.base a).trans e.point) (congrArg ψ.val.base a)
  intro t
  rw [pointMap_comp ρ φ z a e.point,pointMap_comp ρ ψ z a rfl,
    RingHom.comp_apply,RingHom.comp_apply,← map_sub]
  exact Ideal.mem_map_of_mem _ (e.diff e.point rfl t)

theorem postcomp (e : CongruentAt φ ψ y Q) (j : R ⟶ S) :
    CongruentAt (φ ≫ j) (ψ ≫ j) y Q := by
  apply of_diff (φ := φ ≫ j) (ψ := ψ ≫ j) (y := y) (x := j.val.base (ψ.val.base y)) (congrArg j.val.base e.point) rfl
  intro t
  rw [pointMap_comp φ j y e.point rfl,pointMap_comp ψ j y rfl rfl]
  exact e.diff e.point rfl _

end CongruentAt

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
