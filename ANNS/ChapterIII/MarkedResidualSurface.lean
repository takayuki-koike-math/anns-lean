module

public import ANNS.ChapterIII.MarkedResidualCompanion
public import ANNS.ChapterIII.MarkedSurfaceMaximum

/-! # ANNS III.2.71–72. Simultaneous transformations lowering the residual bound on surface neighbourhoods -/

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
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}
open Dimension

def ResidualStep (A : FiniteIdeal R) (n : ℕ) (B : FiniteIdeal R) (m k : ℕ) : Prop :=
  ∃ (T : LocRingSpC) (π : T ⟶ R) (r : Route π k) (D E : FiniteIdeal T),
    r.Unrestricted ∧ r.Follow A n D ∧ r.Follow B (m+1) E ∧ ResidualBound D n E m

theorem Clears.residual (f : Clears (A.mix n B (m+1)) (n*(m+1)) univ k)
    (g : IsComplexManifold R) (hn : 0 < n) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (r : Route π k) (D E : FiniteIdeal T),
      r.Unrestricted ∧ r.Follow A n D ∧ r.Follow B (m+1) E ∧ ResidualBound D n E m := by
  obtain ⟨T,π,r,F,t,w,z⟩ := f
  have a : r.Ends (A.mix n B (m+1)) (n*(m+1)) ∅ :=
    ⟨F,w,eq_empty_iff_forall_notMem.mpr (fun y hy => z ⟨y,hy,rfl⟩ (mem_univ _))⟩
  obtain ⟨D,E,u,v,p⟩ := a.residual g hn
  exact ⟨T,π,r,D,E,t,u,v,p⟩

theorem ResidualBound.surface_step (a : ResidualBound A n B (m+1))
    (g : IsComplexManifold R) (hd : ∀ x, localDim R x ≤ 2)
    (hn : 0 < n) (hc : IsCompact K) :
    ∃ (U : Opens R.space) (k : ℕ), K ⊆ U ∧
      ResidualStep (A.pull (inclusion R U)) n (B.pull (inclusion R U)) m k := by
  have w := a.maximal g hn (Nat.succ_pos _)
  have z : 0 < n*(m+1) := Nat.mul_pos hn (Nat.succ_pos _)
  obtain ⟨d,hd'⟩ : ∃ d, n*(m+1)=d+1 := ⟨n*(m+1)-1,by omega⟩
  rw [hd'] at w
  obtain ⟨U,k,hU,f⟩ := w.surface_near g hd hc
  rw [← hd',FiniteIdeal.pull_mix] at f
  obtain ⟨T,π,r,D,E,t,u,v,p⟩ := f.clears.residual (OpenRestriction.manifold (inclusion R U) g) hn
  exact ⟨U,k,hU,T,π,r,D,E,t,u,v,p⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
