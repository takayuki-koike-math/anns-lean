module

public import ANNS.ChapterIII.NaturalGraphs

/-! # ANNS III.2.71–72. Two distinct entire graphs have no common open germ -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets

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

open Reduction Monomial.Separation SurfaceDescent.Curve
variable {A B C K : Set R.space} {W Y : Set T.space} {P : Set S.space}
variable {f : S ⟶ R} {g : L ⟶ S} {q : S.space} {o : L.space}
open Branches
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {a : E}
variable {F G : H 2 → ℂ} {φ : ℂ → ℂ} {z : H 3} {p : H 2} {t : ℂ}

theorem distinct_germs (u : ∀ p, AnalyticAt ℂ F p) (v : ∀ p, AnalyticAt ℂ G p) (d : F ≠ G)
    (h : z ∈ sheet F) : ¬ ∀ᶠ w in 𝓝 z, w ∈ sheet F → w ∈ sheet G := by
  intro a
  have b : F =ᶠ[𝓝 (foot z)] G := by
    have l := (graph_analytic (u (foot z))).continuousAt
    rw [ContinuousAt,graph_eq h] at l
    filter_upwards [l.eventually a] with p hp
    have y : F p = G (foot (graph F p)) := hp (graph_mem F p)
    rwa [retract] at y
  have l : AnalyticOnNhd ℂ F univ := fun p _ => u p
  have r : AnalyticOnNhd ℂ G univ := fun p _ => v p
  exact d (funext fun p => l.eqOn_of_preconnected_of_eventuallyEq r isPreconnected_univ
    (mem_univ _) b (mem_univ p))

theorem two_sheets (u : ∀ p, AnalyticAt ℂ F p) (v : ∀ p, AnalyticAt ℂ G p) (d : F ≠ G)
    (p : (subspace (affine 3) (sheet F ∪ sheet G)).space) :
    p ∈ singular (subspace (affine 3) (sheet F ∪ sheet G)) ↔
      (emb (affine 3) (sheet F ∪ sheet G)).val.base p ∈ sheet F ∩ sheet G :=
  singular_union (complex 3) (sheet_smooth u) (sheet_smooth v)
    (fun _ h => distinct_germs v u d.symm h.2)
    (fun _ h => distinct_germs u v d h.1) p

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets
