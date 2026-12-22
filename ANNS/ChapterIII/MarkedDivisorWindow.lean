module

public import ANNS.ChapterIII.MarkedDivisorProducts

/-! # ANNS III.2.71–72. A finite list of global prime hypersurfaces valid on one neighbourhood for all supported ideals -/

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

theorem supported_divisor (z : Hypersurface R Z) :
    ∃ L : Weil.Divisor R, Weil.Effective L ∧ Weil.support L = Z ∧
      ∀ P : Weil.Component R, L.val P ≠ 0 ↔ P.val ⊆ Z := by
  have b := invertible_hypersurface z
  let A : FiniteIdeal R :=
    ⟨vanishing R Z,(coherent_of_invertible (example_2_31_i z.1) b).1⟩
  obtain ⟨L,a⟩ := describes z.1 (A := A) b
  have e : A.ideal.support = Z := support_vanishing z.2.1
  exact ⟨L,a.nonneg,a.support.trans e,fun P => (a.nonzero P).trans (by rw [e])⟩

theorem is_component (z : Hypersurface R Z) (P : Weil.Component R) (e : P.val ⊆ Z) :
    P.val ∈ Components.components R Z := by
  obtain ⟨L,hL,w,b⟩ := supported_divisor z
  rw [← w]
  exact (Crossings.component_iff z.1 hL).mpr ⟨P,(b P).mpr e,rfl⟩

structure Covers (c : ι ↪ Weil.Component R) (Z W : Set R.space) : Prop where
  contained : ∀ i, (c i).val ⊆ Z
  covers : ∀ x ∈ W, ∀ P : Weil.Component R, P.val ⊆ Z → x ∈ P.val → P ∈ range c

theorem window (z : Hypersurface R Z) (hc : IsCompact K) :
    ∃ (U : Opens R.space) (ι : Type) (_ : Fintype ι) (c : ι ↪ Weil.Component R),
      K ⊆ U ∧ Covers c Z U := by
  obtain ⟨L,_,_,b⟩ := supported_divisor z
  let M := Weil.meeting L K
  let _ : Fintype M := (Weil.on_compact L hc).fintype
  let c : M ↪ Weil.Component R := ⟨Subtype.val,Subtype.val_injective⟩
  let U : Opens R.space := ⟨interior {x | Weil.through L x ⊆ M},isOpen_interior⟩
  refine ⟨U,M,inferInstance,c,?_,fun i => (b _).mp i.property.1,?_⟩
  · intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [Weil.near L x] with y hy
    intro P hp
    exact ⟨(hy hp).1,x,(hy hp).2,hx⟩
  intro x hx P hs hp
  have w : Weil.through L x ⊆ M := interior_subset hx
  exact ⟨⟨P,w ⟨(b P).mpr hs,hp⟩⟩,rfl⟩

theorem Covers.expand [Fintype ι] (w : Covers c Z W) (z : Hypersurface R Z)
    (a : Modules.Invertible A.ideal.asModule) (t : A.ideal.support ⊆ Z) :
    ∃ u, ∀ x ∈ W, A.atPoint x = term (labels c) x u := by
  obtain ⟨L,b⟩ := describes z.1 a
  refine ⟨_,fun x hx => Divisorial.expand b c ?_⟩
  exact fun P hp => w.covers x hx P (((b.nonzero P).mp hp.1).trans t) hp.2


end Divisorial

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
