module

public import ANNS.ChapterIII.NaturalSubspace

/-! # ANNS III.2.71–72. Singular locus of a union of two smooth sheets with distinct germs -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower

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

theorem nonsingular_side (a : Smooth R A) (x : (subspace R Z).space)
    (b : (emb R Z).val.base x ∈ A)
    (e : A =ᶠ[𝓝 ((emb R Z).val.base x)] Z) : x ∉ singular (subspace R Z) := by
  obtain ⟨n,h⟩ := a.2 _ b
  exact fun d => d ⟨n,(SmoothLocus.at_iff x).mp ((SmoothLocus.congr e).mp h)⟩

theorem singular_union (h : IsComplexSpace R) (a : Smooth R A) (b : Smooth R B)
    (d : ∀ z ∈ A ∩ B, ¬ ∀ᶠ y in 𝓝 z, y ∈ B → y ∈ A)
    (e : ∀ z ∈ A ∩ B, ¬ ∀ᶠ y in 𝓝 z, y ∈ A → y ∈ B)
    (p : (subspace R (A ∪ B)).space) :
    p ∈ singular (subspace R (A ∪ B)) ↔ (emb R (A ∪ B)).val.base p ∈ A ∩ B := by
  let x := (emb R (A ∪ B)).val.base p
  have ab := analytic_union a.1 b.1
  constructor
  · intro s
    have l : x ∈ A ∪ B := member ab p
    constructor
    · by_contra hx
      refine nonsingular_side b p (l.resolve_left hx) ?_ s
      filter_upwards [(analytic_closed a.1).isOpen_compl.mem_nhds hx] with y hy
      exact ⟨Or.inr,fun t => t.resolve_left hy⟩
    by_contra hx
    refine nonsingular_side a p (l.resolve_right hx) ?_ s
    filter_upwards [(analytic_closed b.1).isOpen_compl.mem_nhds hx] with y hy
    exact ⟨Or.inl,fun t => t.resolve_right hy⟩
  rintro l ⟨n,t⟩
  have g : SmoothLocus.At R (A ∪ B) x n := (SmoothLocus.at_iff p).mpr t
  have w := g.irreducible h (analytic_all.mp ab _)
  rcases w.cover h (analytic_all.mp a.1 x) (analytic_all.mp b.1 x) (set_union x A B).le with u|u
  · exact d _ l ((set_le.mp u).mono fun _ hz hv => hz (Or.inr hv))
  exact e _ l ((set_le.mp u).mono fun _ hz hv => hz (Or.inl hv))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower
