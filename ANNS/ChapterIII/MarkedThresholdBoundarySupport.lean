module

public import ANNS.ChapterIII.MarkedRouteBoundary

/-! # ANNS III.2.71–72. Tracking the total boundary as a set versus tracking its monomial factors -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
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

open SurfaceDescent Monomial
namespace Threshold
variable {D : ι → Set R.space} {C : Finset ι} {u : ι → ℕ} {i : ι}
    {A : FiniteIdeal R} {E : Faces ι}
variable [Fintype ι]
variable {F : σ → Set T.space} [Fintype σ]
variable {τ : Type} {G : τ → Set S.space} [Fintype τ]
    {h : Boundary D} {f : Boundary F} {g : Boundary G}
variable {K : Set R.space} {B : FiniteIdeal T} {r : Route π k}
variable {j : S ⟶ R} {q : L ⟶ S} {W : Set R.space}
variable {s : Route ρ d} {A' : FiniteIdeal R} {B' : FiniteIdeal T}
open OpenRestriction
open Dimension
variable {δ : Dimension.Value}

theorem single_subset (h : Boundary D) (u : ι → ℕ) :
    (single h u).ideal.support ⊆ selected D Finset.univ := by
  intro x hx
  obtain ⟨i,hi,_⟩ := ((h.presentation (fun _ : Unit => u)).support h x).mp hx ()
  exact ⟨i,Finset.mem_univ _,hi⟩

theorem single_all (h : Boundary D) :
    (single h (fun _ => 1)).ideal.support = selected D Finset.univ := by
  refine Subset.antisymm (single_subset h _) ?_
  rintro x ⟨i,_,hi⟩
  exact ((h.presentation (fun _ : Unit => fun _ => 1)).support h x).mpr
    (fun _ => ⟨i,hi,Nat.zero_lt_one⟩)

theorem Compatible.simple (a : Compatible r h f) :
    Simple T (r.boundary h.manifold (selected D Finset.univ)) := by
  obtain ⟨v,e⟩ := a.preserves (fun _ => 1)
  obtain ⟨t,w⟩ := a.exceptional
  have z := Threshold.simple f (v+t)
  rw [single_add,← e,← w,FiniteIdeal.support_mul,FiniteIdeal.support_pull,single_all] at z
  exact z

theorem supported_pull (r : Route π k) (h : Boundary D) (u : ι → ℕ) :
    Modules.Invertible ((single h u).pull π).ideal.asModule ∧
    ((single h u).pull π).ideal.support ⊆ r.boundary h.manifold (selected D Finset.univ) := by
  refine ⟨(r.zero _).invertible h.manifold (invertible h u),?_⟩
  rw [FiniteIdeal.support_pull]
  exact (preimage_mono (single_subset h u)).trans subset_union_left

theorem compatible_square (r : Route π k) (h : Boundary D)
    {Y V : Set T.space} (z : Simple T Y)
    (u : r.boundary h.manifold (selected D Finset.univ) ⊆ Y)
    {c : σ ↪ Weil.Component T} (w : Divisorial.Covers c Y V)
    [LocallyRingedSpace.IsOpenImmersion j.val] (a : Square j q π)
    (e : range a.lift.val.base ⊆ V)
    {t : Route q k} (p : t.exceptionalProduct (OpenRestriction.manifold j h.manifold) =
      (r.exceptionalProduct h.manifold).pull a.lift) :
    Compatible t (h.restrict j) ((Divisorial.boundary z c w.contained).restrict a.lift) := by
  constructor
  · intro d
    obtain ⟨b,s⟩ := supported_pull r h d
    obtain ⟨l,v⟩ := w.display z b (s.trans u)
    refine ⟨l,?_⟩
    rw [← restricted h d j,← FiniteIdeal.pull_comp,← a.comm,FiniteIdeal.pull_comp]
    exact v _ e
  obtain ⟨d,b⟩ := w.display z (A := r.exceptionalProduct h.manifold)
    (r.exceptional_line h.manifold) (subset_union_right.trans u)
  exact ⟨d,p.trans (b _ e)⟩


end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
