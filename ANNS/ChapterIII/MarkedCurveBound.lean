module

public import ANNS.ChapterIII.MarkedCartierDescent
public import ANNS.ChapterIII.CurveLiftCrossings

/-! # ANNS III.2.71–72. Resolution of arbitrary marks on curves, allowing components of infinite order -/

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
open Components
variable {W K : Set R.space}
open Dimension

theorem curve_stage (g : IsComplexManifold R) (hd : ∀ x, localDim R x ≤ 1)
    (w : AnalyticSubset R W) (v : Dense Wᶜ) : Stage (𝟙 R) W := by
  have h := example_2_31_i g
  refine cartier_stage g (Curve.thin h hd w v).2 v ?_
  apply invertible_of_principal_stalks g (finite_vanishing h w) _
    (CurveBlowup.principal_germ g hd _)
  rwa [support_vanishing w]

theorem curve_bound (g : IsComplexManifold R) (hd : ∀ x, localDim R x ≤ 1)
    (hc : IsCompact K) (A : FiniteIdeal R) (hn : 0 < n) :
    ∃ k, ClearsBoundary A n K k := by
  obtain ⟨k,a⟩ := boundary_bound g hc A hn
  exact ⟨k,a.solve g (fun _ => curve_stage g hd)⟩

theorem Route.Follow.dense (f : r.Follow A n D) (ha : Dense A.ideal.supportᶜ) :
    Dense D.ideal.supportᶜ := by
  induction r with
  | chart i =>
    rw [show D = A.pull i from f]
    change Dense (extendIdeal i A.ideal).supportᶜ
    rw [extend_support,← preimage_compl]
    exact dense_open i ha
  | blow b =>
    obtain ⟨a,rfl⟩ := f
    exact a.dense A.finite b ha
  | comp _ _ ih il =>
    obtain ⟨C,e,v⟩ := f
    exact il v (ih e ha)

theorem ClearsBoundary.clears (g : IsComplexManifold R) (a : ClearsBoundary A n K k)
    (ha : Dense A.ideal.supportᶜ) (hn : 0 < n) : Clears A n K k := by
  obtain ⟨T,π,r,D,p,f,v⟩ := a
  have t := f.dense ha
  refine ⟨T,π,r,D,p,f,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  apply v y
  refine ⟨hy,fun e => ?_⟩
  exact stalk_ne_bot t (D.ideal.finite_iff.mp D.finite y)
    ((interior_iff_bot (r.manifold g) hn).mp e)

theorem curve_clears (g : IsComplexManifold R) (hd : ∀ x, localDim R x ≤ 1)
    (hc : IsCompact K) (ha : Dense A.ideal.supportᶜ) (hn : 0 < n) :
    ∃ k, Clears A n K k := by
  obtain ⟨k,b⟩ := curve_bound g hd hc A hn
  exact ⟨k,b.clears g ha hn⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
