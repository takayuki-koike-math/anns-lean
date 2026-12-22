module

public import ANNS.ChapterIII.SamuelSaturationBlow

/-! # ANNS III.2.71–72. Logarithmic lifting through an open map -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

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

open ComplexTangent
variable {H₀ : ℕ → ℕ} {p : Ω}
variable {Γ : Comparisons R}

variable {J₀ : DefiningIdeal T}
open Monomial Adapted
attribute [local instance] Form.immersion Panel.immersion

theorem generator_regular (h : Modules.Invertible I.asModule) {a : LocalRing R x}
    (g : I.atPoint x = Ideal.span {a}) : a ∈ nonZeroDivisors (LocalRing R x) := by
  obtain ⟨t,r,e⟩ := (line_iff.mpr h).generator x
  have u : t ∈ Ideal.span {a} := by rw [← g,e]; exact Ideal.mem_span_singleton_self _
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp u
  exact (mul_mem_nonZeroDivisors.mp r).1

def HasLiftAt (π : T ⟶ R) (J : DefiningIdeal T) (y : T.space) :=
  ∃ a : LocalRing T y, J.atPoint y = Ideal.span {a} ∧
    LogLift (constants R (π.val.base y)) (constants T y) (Pullback.sharp π y) a

theorem HasLiftAt.post {J₁ : DefiningIdeal S} {z : S.space} (h : HasLiftAt ρ J₁ z) (π : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion π.val] :
    HasLiftAt (ρ ≫ π) J₁ z := by
  obtain ⟨a,e,t⟩ := h
  refine ⟨a,e,?_⟩
  have r := log_comp (log_equiv (openStalk π (ρ.val.base z)) (compatible π _)) t
    (by rw [map_one]; exact one_mem _)
  rw [map_one,one_mul] at r
  rw [sharp_comp]
  exact r

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
