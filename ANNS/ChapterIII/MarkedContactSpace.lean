module

public import ANNS.ChapterIII.MarkedOrderRestriction

/-! # ANNS III.2.71–72. The contact hypersurface as a complex manifold one dimension lower -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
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
variable {p : Ω}

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)

theorem smooth_object (g : IsComplexManifold R) (w : Smooth R Z) :
    IsComplexManifold (vanishing R Z).object := by
  obtain ⟨he,hc,_,_⟩ := Reduction.canonical (example_2_31_i g) w.1
  refine ⟨hc.hausdorff,hc.countable,fun p => ?_⟩
  obtain ⟨d,hd⟩ := w.2 p.val (he.le p.property)
  exact ⟨d,(SmoothLocus.at_iff p).mp hd⟩

theorem SimpleEquation.manifold (g : IsComplexManifold R) (w : SimpleEquation M) :
    IsComplexManifold M.ideal.object := by
  have e := smooth_object g (w.smooth g)
  rwa [w.reduced g] at e

theorem SimpleEquation.dim (g : IsComplexManifold R) (w : SimpleEquation M)
    (y : M.ideal.base) (hn : ModeledAt R y.val (n+1)) :
    ModeledAt M.ideal.object y n := by
  obtain ⟨k,v⟩ := (w.divisor_at g y.property).1
  have t : k = n := Nat.succ.inj (v.1.unique hn)
  subst k
  have r := v.2
  obtain ⟨p,hp,he⟩ := r
  have h : ∃ p : (vanishing R M.ideal.support).base, p.val = y.val ∧
      ModeledAt (vanishing R M.ideal.support).object p n := ⟨p,hp,he⟩
  rw [w.reduced g] at h
  obtain ⟨q,hq,hh⟩ := h
  exact (show q = y from Subtype.ext hq) ▸ hh

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
