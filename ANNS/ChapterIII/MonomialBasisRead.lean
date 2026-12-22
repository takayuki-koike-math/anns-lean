module

public import ANNS.ChapterIII.MonomialBasisSystem

/-! # ANNS III.2.71–72. Reading a labelled chart as a system of generators of the local ring. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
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

variable {R' : LocRingSpC} {p : Ω} {a : Form R Z x m (n+1)}

attribute [local instance] Panel.immersion
variable {W : Set R.space} {i : ι} {k : ℕ}

open Marked Marked.Divisorial
variable {E : σ → Set R.space} {p₀ : Ω} {s₀ : Finset (Fin m)}
    {f : model Ω ⟶ R}
attribute [local instance] Patch.immersion

variable {j : model Ω ⟶ R} {d : ℕ}

theorem read_system (j : model Ω ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion j.val] (p : Ω) (hp : p.val = 0)
    (hx : j.val.base p = x) (l : through D x ↪ Fin m)
    (u : ∀ i : through D x, ∀ q : Ω, j.val.base q ∈ D i.val ↔ q.val (l i) = 0) :
    ∃ b : LocalBasis D x m, ∀ (W : Set R.space) {r : ℕ} (k : Fin r → Fin m),
      j.val.base ⁻¹' W = flat Ω k →
        (vanishing R W).atPoint x = Ideal.span (range (b.param ∘ k)) := by
  subst x
  obtain ⟨s,t,v⟩ := from_parametrization j p hp
  refine ⟨⟨(model_pure Ω p).open_image j,s,t,l,?_⟩,v⟩
  intro i
  have e : j.val.base ⁻¹' D i.val = flat Ω (fun _ : Fin 1 => l i) := by
    ext q
    change j.val.base q ∈ D i.val ↔ ∀ _ : Fin 1, (show Ω from q).val (l i) = 0
    simpa using u i q
  simpa only [Function.comp_def,Set.range_const] using v _ _ e

theorem Axes.basis (a : Axes D x) : Nonempty (LocalBasis D x a.dim) := by
  obtain ⟨b,_⟩ := read_system a.map a.p a.zero a.here a.slot (fun i => a.on i.property)
  exact ⟨b⟩

theorem CenterAxes.basis (c : CenterAxes D Z x m r) :
    Nonempty (CenterBasis D Z x m r) := by
  obtain ⟨b,t⟩ := read_system c.chart.map c.chart.center c.chart.zero c.chart.here c.slot c.plane
  exact ⟨⟨b,t Z (normalSlots m r) (pre_flat c.chart)⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
