module

public import ANNS.ChapterIII.MarkedSliceChangeOver

/-! # ANNS III.2.71–72. Compatibility of two coefficient charts after an arbitrary permissible route. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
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
variable {f f' : S ⟶ T} {z : S.space} {H₂ C₁ : FiniteIdeal T}
    {B₁ : FiniteIdeal R} {V₂ : Set S.space}
attribute [local instance] EquationChange.lOpen EquationChange.rOpen

variable {c : EquationChange A C B M H₁ ℱ x}
attribute [local instance] SliceChange.lOpen SliceChange.rOpen
variable {u : M.ideal.object.space} {v : H₁.ideal.object.space}

/-- Compare the coefficient data on two different hypersurfaces over the same
point after a common permissible sequence. The map back to the initial comparison
is retained even if only some initial open charts will be used in descent. -/
theorem Contact.over_slices [Finite ι] (v : Contact h A n M) (w : Contact h A n H₁)
    (b : Boundary (augmented M.ideal.support ℱ))
    (b' : Boundary (augmented H₁.ideal.support ℱ))
    (u : r.Follow A (n+1) D) (hy : y ∈ locus D.ideal (n+1))
    (z₁ : N.ideal.object.space) (z₂ : H₂.ideal.object.space)
    (h₁ : N.ideal.inclusionMap.val.base z₁ = y) (h₂ : H₂.ideal.inclusionMap.val.base z₂ = y)
    (p : r.Follow M 1 N) (p' : r.Follow H₁ 1 H₂)
    (f : r.Follow ((A.homogenize h n).coefficient h n) (factorial (n+1)) F₁)
    (a : N.ideal.object ⟶ M.ideal.object) (d : H₂.ideal.object ⟶ H₁.ideal.object)
    (e : a ≫ M.ideal.inclusionMap = N.ideal.inclusionMap ≫ π)
    (e' : d ≫ H₁.ideal.inclusionMap = H₂.ideal.inclusionMap ≫ π) :
    ∃ (c : EquationChange (A.homogenize h n) ((A.homogenize h n).coefficient h n)
        (A.derived h n) M H₁ ℱ (π.val.base y))
      (s : SliceChange c) (L : LocRingSpC) (l : L ⟶ N.ideal.object)
      (j : L ⟶ H₂.ideal.object) (o : L.space) (t : L ⟶ (M.pull c.left).ideal.object),
      LocallyRingedSpace.IsOpenImmersion l.val ∧ LocallyRingedSpace.IsOpenImmersion j.val ∧
      l.val.base o = z₁ ∧ j.val.base o = z₂ ∧
      t ≫ s.left = l ≫ a ∧ t ≫ s.right = j ≫ d ∧
      (F₁.pull N.ideal.inclusionMap).pull l = (F₁.pull H₂.ideal.inclusionMap).pull j ∧
      inverse l (inverse N.ideal.inclusionMap (r.family ℱ)) =
        inverse j (inverse H₂.ideal.inclusionMap (r.family ℱ)) ∧
      Set.EqOn (l ≫ N.ideal.inclusionMap).val.base (j ≫ H₂.ideal.inclusionMap).val.base
        (l.val.base ⁻¹' locus (F₁.pull N.ideal.inclusionMap).ideal (factorial (n+1))) := by
  obtain ⟨P,F,E,N',H',_,g,k,l,j,eq,m,_,c,c',q,i₁,i₂⟩ := v.change_after w b b' u hy
  obtain rfl := p.unique l
  obtain rfl := p'.unique j
  obtain rfl := f.unique g
  obtain ⟨s⟩ := c.slice
  obtain ⟨s'⟩ := c'.slice
  obtain ⟨o,t₁,t₂⟩ := s'.through h₁ h₂
  obtain ⟨t,_,t₃,t₄⟩ := s.over s' q i₁ i₂ a d e e'
  refine ⟨c,s,_,s'.left,s'.right,o,t,s'.lOpen,s'.rOpen,t₁,t₂,t₃,t₄,s'.coeff,s'.labels,
    s'.fixed m ?_⟩
  rw [← Equivalent.loci eq]
  exact u.support_last h k

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
