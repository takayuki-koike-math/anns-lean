module

public import ANNS.ChapterIII.MonomialAxisBoundary

/-! # ANNS III.2.71–72. From coordinate germs in a noncentered chart to a simultaneous centered chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1680000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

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
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

theorem axes_of_local [Finite ι] (hc : ∀ i, IsClosed (D i))
    (f : model Ω ⟶ R) [LocallyRingedSpace.IsOpenImmersion f.val]
    (p : Ω) (hp : f.val.base p = x) (s : through D x ↪ Fin m)
    (h : ∀ i : through D x, ∀ᶠ q in 𝓝 p, f.val.base q ∈ D i.val ↔ q.val (s i) = 0) :
    Nonempty (Axes D x) := by
  have ha (i : ι) : ∀ᶠ q in 𝓝 p, f.val.base q ∈ D i ↔
      ∃ hi : x ∈ D i, q.val (s ⟨i,hi⟩) = 0 := by
    by_cases hi : x ∈ D i
    · filter_upwards [h ⟨i,hi⟩] with q hq
      exact hq.trans ⟨fun e => ⟨hi,e⟩,fun ⟨_,e⟩ => e⟩
    have ho : IsOpen (f.val.base ⁻¹' (D i)ᶜ) := (hc i).isOpen_compl.preimage f.val.base.hom.continuous
    have hn : p ∈ f.val.base ⁻¹' (D i)ᶜ := by
      change f.val.base p ∉ D i
      rwa [hp]
    filter_upwards [ho.mem_nhds hn] with q hq
    exact iff_of_false hq fun ⟨e,_⟩ => hi e
  have hz (i : through D x) : p.val (s i) = 0 :=
    (h i).self_of_nhds.mp (hp.symm ▸ (show x ∈ D i.val from i.property))
  obtain ⟨B,g,o,hg,hz',he,ha',eq⟩ := reframe p (Equiv.refl (Fin m)) (eventually_all.mpr ha)
  refine ⟨m,B,g ≫ f,inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (g.val ≫ f.val)),
    o,hz',congrArg f.val.base he |>.trans hp,s,?_⟩
  intro i q
  refine (ha' q i).trans (exists_congr fun hi => ?_)
  rw [eq,hz,add_zero]
  rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
