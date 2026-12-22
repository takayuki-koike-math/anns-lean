module

public import ANNS.ChapterIII.MarkedThresholdExponent

/-! # ANNS III.2.71–72. Tracking both old monomials and the whole accumulated exceptional product -/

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

structure Compatible (r : Route π k) (h : Boundary D) (f : Boundary F) : Prop where
  preserves : Preserves π h f
  exceptional : ∃ t, r.exceptionalProduct h.manifold = single f t

namespace Compatible

theorem chart (h : Boundary D) (π : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion π.val] :
    Compatible (.chart π) h (h.restrict π) :=
  ⟨Preserves.chart h π,0,(single_zero _).symm⟩

theorem identity (h : Boundary D) [LocallyRingedSpace.IsOpenImmersion (𝟙 R : R ⟶ R).val] :
    Compatible (.chart (𝟙 R)) h h :=
  ⟨Preserves.id h,0,(single_zero _).symm⟩

theorem comp (a : Compatible r h f) (b : Compatible s f g) :
    Compatible (r.comp s) h g := by
  obtain ⟨u,e⟩ := a.exceptional
  obtain ⟨v,z⟩ := b.exceptional
  obtain ⟨t,w⟩ := b.preserves u
  refine ⟨a.preserves.comp b.preserves,t+v,?_⟩
  rw [Route.exceptional_comp,e,w,z,single_add]

theorem restrict (a : Compatible r h f) [LocallyRingedSpace.IsOpenImmersion j.val]
    (b : Square j q π) {t : Route q k}
    (e : t.exceptionalProduct (OpenRestriction.manifold j h.manifold) =
      (r.exceptionalProduct h.manifold).pull b.lift) :
    Compatible t (h.restrict j) (f.restrict b.lift) := by
  obtain ⟨v,hv⟩ := a.exceptional
  refine ⟨a.preserves.restrict b,v,?_⟩
  rw [e,hv,restricted]

theorem controlled (a : Compatible r h f) (w : r.Follow (single h u) n B) :
    ∃ v, B = single f v := by
  obtain ⟨v,e⟩ := a.preserves u
  obtain ⟨t,z⟩ := a.exceptional
  rw [w.total h.manifold,z,← single_smul] at e
  exact ⟨_,quotient e.symm⟩

theorem log (a : Compatible r h f) (w : r.Ends A 1 ∅) (p : r.Unrestricted)
    (e : Dense A.ideal.supportᶜ) : LogResolution A.ideal π := by
  obtain ⟨_,z⟩ := a.exceptional
  exact w.monomial_log h.manifold p e z

end Compatible


end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
