module

public import ANNS.ChapterIII.MarkedTransportCoefficient

/-! # ANNS III.2.71–72. Checking congruence on any finite generating set of the maximal ideal. -/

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

theorem pointMap_maximal (φ : T ⟶ R) (y : T.space) (e : φ.val.base y = x)
    {z : LocalRing R x} (v : z ∈ maximalIdeal (LocalRing R x)) :
    pointMap φ y e z ∈ maximalIdeal (LocalRing T y) := by
  subst x
  exact fun u => v ((isUnit_map_iff (Pullback.sharp φ y) z).mp u)

theorem CongruentAt.parameters [Fintype ι] (g : IsComplexManifold T)
    (a : φ.val.base y = x) (b : ψ.val.base y = x) (s : ι → LocalRing R x)
    (u : maximalIdeal (LocalRing R x) = Ideal.span (range s))
    (w : ∀ i, pointMap φ y a (s i) - pointMap ψ y b (s i) ∈ Q) :
    CongruentAt φ ψ y Q := by
  let _ := ((corollary_2_5 g).2 y).1
  let f := pointMap φ y a
  let t := pointMap ψ y b
  let δ := f.toAddMonoidHom - t.toAddMonoidHom
  let L := Ideal.span (range δ)
  apply CongruentAt.of_diff a b
  refine Taylor.on_parameters (complex_residue R x) u δ ?_ ?_
  · intro c
    change pointMap φ y a _ - pointMap ψ y b _ = 0
    rw [pointMap_constant,pointMap_constant,sub_self]
  · intro i z
    change f (s i * z) - t (s i * z) ∈ Q ⊔ maximalIdeal (LocalRing T y) * L
    have v : f (s i) ∈ maximalIdeal (LocalRing T y) :=
      pointMap_maximal φ y a (u.symm ▸ Ideal.subset_span (mem_range_self i))
    rw [map_mul,map_mul,show f (s i) * f z - t (s i) * t z =
      f (s i) * (f z - t z) + (f (s i) - t (s i)) * t z by ring]
    exact Ideal.add_mem _
      (Ideal.mem_sup_right (Ideal.mul_mem_mul v
        (show f z - t z ∈ L from Ideal.subset_span ⟨z,rfl⟩)))
      (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (w i)))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
