module

public import ANNS.ChapterIII.MarkedSurfaceHigherAway

/-! # ANNS III.2.71–72. A permissible point blow-up decreases the number needing the largest bound -/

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

namespace FullBound

theorem drop_point (g : IsComplexManifold R) (hd : Dense A.ideal.supportᶜ)
    (hn : 0 < n) (z : FullRegular A n) (v : FullBound A n (K ∩ Higher A n) (k+1))
    (hx : x ∈ Pending A n K k) (hf : (K ∩ Higher A n).Finite)
    (e : locus A.ideal n =ᶠ[𝓝 x] ({x} : Set R.space))
    (b : Stage π {x}) (a : AlongCenter A.ideal {x} n) :
    FullBound (A.up b a) n ((π.val.base ⁻¹' K) ∩ Higher (A.up b a) n) (k+1) ∧
    (Pending (A.up b a) n (π.val.base ⁻¹' K) k).ncard < (Pending A n K k).ncard := by
  have hv := (points (k := k+1) (A := A) (n := n) (K := K ∩ Higher A n)).mp v
  have p := step_at g hd hn z (hv x hx.1) b a e
  have f (y : T.space) (hy : π.val.base y ≠ x) (d : ℕ)
      (u : FullBound A n {π.val.base y} d) : FullBound (A.up b a) n {y} d :=
    points.mp (away g hd hn z u b a (singleton_subset_iff.mpr hy)) y rfl
  constructor
  · apply (points (k := k+1)).mpr
    intro y hy
    by_cases t : π.val.base y = x
    · exact (points (k := k+1) (A := A.up b a) (n := n) (K := π.val.base ⁻¹' {x})).mp
        (succ (RegularCenter.manifold g b) p) y t
    exact f y t (k+1) (hv _ ⟨hy.1,(higher_away b a t).mp hy.2⟩)
  have hf' : (Pending A n K k).Finite := hf.subset (fun _ h => h.1)
  have lt : Pending A n K k \ {x} ⊂ Pending A n K k :=
    ⟨sdiff_subset,fun h => (h hx).2 (mem_singleton _)⟩
  have hm (y) (hy : y ∈ Pending (A.up b a) n (π.val.base ⁻¹' K) k) :
      π.val.base y ∈ Pending A n K k \ {x} := by
    have t : π.val.base y ≠ x := fun he => hy.2 (points.mp p y he)
    exact ⟨⟨⟨hy.1.1,(higher_away b a t).mp hy.1.2⟩,fun h => hy.2 (f y t k h)⟩,t⟩
  exact lt_of_le_of_lt (ncard_le_ncard_of_injOn _ hm
    (fun y hy _ _ he => b.over.away.injective (hm y hy).2 he) (hf'.subset sdiff_subset))
    (ncard_lt_ncard lt hf')

end FullBound

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
