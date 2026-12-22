module

public import ANNS.ChapterIII.MarkedDivisorAxes

/-! # ANNS III.2.71–72. Simultaneous monomial form of all invertible ideals supported on a fixed SNC hypersurface -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1950000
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

namespace Divisorial
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal
open Cartier.Twist
variable {P Q : Weil.Component R} {L₁ L₂ : Weil.Divisor R}
    {f g : Along.Family R}
variable {c : ι ↪ Weil.Component R}
open Monomial
variable {W : Set R.space}
open Branches
attribute [local instance] Patch.immersion
variable {p : Ω} {s₀ : Finset (Fin m)} {a₀ : Patch R x}
    {i : model Ω ⟶ R} {B₀ : Set (model Ω).space}
variable [Fintype ι]

theorem Covers.selected_eq (v : Covers c Z W) (z : Hypersurface R Z) :
    ∀ x ∈ W, x ∈ selected (labels c) Finset.univ ↔ x ∈ Z := by
  obtain ⟨L,_,e,b⟩ := supported_divisor z
  intro x hx
  constructor
  · rintro ⟨j,_,t⟩
    exact v.contained j t
  intro h
  obtain ⟨P,hP,hx'⟩ := e.ge h
  obtain ⟨j,rfl⟩ := v.covers x hx P ((b P).mp hP) hx'
  exact ⟨j,Finset.mem_univ _,hx'⟩

theorem Covers.display (v : Covers c Z W) (z : Simple R Z)
    (a : Modules.Invertible A.ideal.asModule) (b : A.ideal.support ⊆ Z) :
    ∃ u, ∀ {T : LocRingSpC} (j : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion j.val],
      range j.val.base ⊆ W →
      A.pull j = Threshold.single ((boundary z c v.contained).restrict j) u := by
  obtain ⟨u,e⟩ := v.expand z.1.1 a b
  refine ⟨u,fun j _ hj => ?_⟩
  apply FiniteIdeal.ext
  intro y
  rw [FiniteIdeal.pull_at,Threshold.stalk,e _ (hj (mem_range_self y))]
  exact term_inverse _ _ _ _

theorem Covers.support (v : Covers c Z W) (z : Hypersurface R Z)
    (j : T ⟶ R) (hj : range j.val.base ⊆ W) :
    selected (inverse j (labels c)) Finset.univ = j.val.base ⁻¹' Z := by
  ext y
  exact v.selected_eq z _ (hj (mem_range_self y))

theorem simultaneous (z : Simple R Z) (hc : IsCompact K) :
    ∃ (U : Opens R.space) (ι : Type) (_ : Fintype ι) (D : ι → Set (R.restrict U).space)
      (b : Boundary D), K ⊆ U ∧
      selected D Finset.univ = (inclusion R U).val.base ⁻¹' Z ∧
      ∀ A : FiniteIdeal R, Modules.Invertible A.ideal.asModule → A.ideal.support ⊆ Z →
        ∃ u, A.pull (inclusion R U) = Threshold.single b u := by
  obtain ⟨U,ι,hι,c,hU,v⟩ := window z.1.1 hc
  have r : range (inclusion R U).val.base ⊆ (U : Set R.space) :=
    (OpenLift.incl_range R U).le
  refine ⟨U,ι,hι,_,(boundary z c v.contained).restrict (inclusion R U),
    hU,v.support z.1.1 _ r,?_⟩
  intro A a e
  obtain ⟨u,t⟩ := v.display z a e
  exact ⟨u,t _ r⟩


end Divisorial

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
