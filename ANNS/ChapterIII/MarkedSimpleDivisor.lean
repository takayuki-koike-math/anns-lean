module

public import ANNS.ChapterIII.MarkedModelDivisor

/-! # ANNS III.2.71–72. Equivalence of simple equations with reduced smooth hypersurfaces -/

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
variable {p : Ω}

variable {A B C H₁ : FiniteIdeal R} {D E F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
attribute [local instance] Patch.immersion

namespace SimpleEquation

variable (g : IsComplexManifold R) (e : SimpleEquation A)
include g e

theorem divisor_at (hx : x ∈ A.ideal.support) :
    (∃ k, DivisorAt R A.ideal.support x k) ∧
      (vanishing R A.ideal.support).atPoint x = A.atPoint x := by
  let a := g.chart.patches x
  have s : (A.pull a.i).ideal.support = a.i.val.base ⁻¹' A.ideal.support := extend_support a.i _
  have p : a.center ∈ (A.pull a.i).ideal.support := by rwa [s,mem_preimage,a.atCenter]
  obtain ⟨⟨k,hk⟩,he⟩ := model_divisor (e.pull a.i) p
  rw [s] at hk he
  rw [← a.atCenter]
  refine ⟨⟨k,(DivisorAt.open_iff _ _ _).mpr hk⟩,?_⟩
  rw [← IdentityGluing.vanishing_pull,extended_stalk,FiniteIdeal.pull_at] at he
  exact (Function.LeftInverse.injective (g := Ideal.comap (Pullback.sharp a.i a.center))
    (fun J => J.comap_map_of_bijective _ (openStalk a.i a.center).bijective)) he

theorem smooth : Smooth R A.ideal.support := by
  refine ⟨analytic_support _ A.finite,fun x hx => ?_⟩
  obtain ⟨k,hk⟩ := (e.divisor_at g hx).1
  exact ⟨k,hk.2⟩

theorem codimension : PureCodim R A.ideal.support 1 := by
  intro x hx
  obtain ⟨k,hk⟩ := (e.divisor_at g hx).1
  exact hk.codim

theorem reduced : vanishing R A.ideal.support = A.ideal := by
  apply DefiningIdeal.ext_stalk
  intro x
  by_cases hx : x ∈ A.ideal.support
  · exact (e.divisor_at g hx).2
  rw [A.ideal.off_support hx]
  exact DefiningIdeal.off_support _ (by rw [support_vanishing (e.smooth g).1]; exact hx)

theorem simple : Simple R A.ideal.support :=
  Adapted.smooth_simple g (e.smooth g) (e.codimension g)

end SimpleEquation

theorem simple_iff (h : IsComplexManifold R) : SimpleEquation A ↔
    Smooth R A.ideal.support ∧ PureCodim R A.ideal.support 1 ∧
      vanishing R A.ideal.support = A.ideal := by
  refine ⟨fun e => ⟨e.smooth h,e.codimension h,e.reduced h⟩,?_⟩
  rintro ⟨w,t,e⟩
  have v : Codimension.Hypersurface R A.ideal.support := ⟨h,w.1,t⟩
  refine ⟨e ▸ invertible_hypersurface v,?_⟩
  intro x hx
  have g := (locus_one A.ideal).le (locus_anti A.ideal (by decide : 1 ≤ 1+1) hx)
  have u := Along.not_in_square v (SmoothLocus.regularPart_iff.mpr (w.2 x g))
  rw [e] at u
  exact u hx

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
