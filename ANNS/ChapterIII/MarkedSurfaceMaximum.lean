module

public import ANNS.ChapterIII.MarkedSurfaceChart

/-! # ANNS III.2.71–72. Canonical reduction of maximal order on a surface without a global contact equation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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
variable {W : Set M.ideal.object.space}
variable {K : Set R.space}
open Dimension

namespace MaximalOrder
variable (g : IsComplexManifold R) (hd : ∀ x, localDim R x ≤ 2)
    (a : MaximalOrder A.ideal (n+1))
include g hd a

theorem surface_smooth : Smooth R (locus A.ideal (n+1)) := by
  refine ⟨analytic_locus g A.finite _,?_⟩
  intro x hx
  exact (surface_point g hd (A := A) (x := x) (a.exact hx)).1

theorem surface_bound (hc : IsCompact K) : ∃ k, FullBound A (n+1) K k := by
  apply FullBound.compact g hc
  intro x _
  by_cases hx : x ∈ locus A.ideal (n+1)
  · exact (surface_point g hd (A := A) (x := x) (a.exact hx)).2
  exact ⟨0,FullBound.near_off g hx⟩

theorem surface_full (hc : IsCompact K) : ∃ k, ClearsFull A (n+1) K k := by
  obtain ⟨k,v⟩ := a.surface_bound g hd hc
  refine ⟨k,v.realize g (a.dense g A.finite) (Nat.succ_pos n) ?_⟩
  intro T π d r D _ w
  apply (w.follow.maximum g a).surface_smooth (r.manifold g)
  intro y
  rw [r.localDim g y]
  exact hd _

theorem surface_near (hc : IsCompact K) :
    ∃ (U : Opens R.space) (k : ℕ), K ⊆ U ∧
      ClearsFull (A.pull (inclusion R U)) (n+1) univ k := by
  obtain ⟨k,w⟩ := a.surface_full g hd hc
  obtain ⟨U,hU,f⟩ := w.on_open g
  exact ⟨U,k,hU,f⟩

end MaximalOrder

theorem ClearsFull.lower (g : IsComplexManifold R) (u : MaximalOrder A.ideal (n+1))
    (a : ClearsFull A (n+1) univ k) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (r : Route π k) (D : FiniteIdeal T),
      r.Unrestricted ∧ r.FullCentres A (n+1) D ∧ Steps π (locus A.ideal (n+1)) k ∧
      Over π (locus A.ideal (n+1)) ∧ IsComplexManifold T ∧ MaximalOrder D.ideal n := by
  obtain ⟨T,π,r,D,p,f,v⟩ := a
  exact ⟨T,π,r,D,p,f,f.follow.steps g p,
    f.follow.modification g p (Nat.succ_pos _) (u.dense g A.finite),r.manifold g,
    fun y hy => v ⟨y,hy,rfl⟩ (mem_univ _)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
