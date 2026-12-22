module

public import ANNS.ChapterIII.MonomialBasisRead

/-! # ANNS III.2.71–72. Characterizing labelled normal crossings by generators at each stalk. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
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

theorem LocalBasis.chart (h : IsComplexManifold R)
    (a : ∀ i, AnalyticSubset R (D i)) (b : LocalBasis D x (n+1)) :
    ∃ (Ω : Opens (H (n+1))) (j : model Ω ⟶ R) (o : Ω),
      LocallyRingedSpace.IsOpenImmersion j.val ∧ o.val = 0 ∧ j.val.base o = x ∧
      (∀ i : through D x, ∀ᶠ q : Ω in 𝓝 o, j.val.base q ∈ D i.val ↔ q.val (b.slot i) = 0) ∧
      ∀ (W : Set R.space) {k : ℕ} (l : Fin k → Fin (n+1)), AnalyticSubset R W →
        (vanishing R W).atPoint x = Ideal.span (range (b.param ∘ l)) →
        ∀ᶠ q : Ω in 𝓝 o, j.val.base q ∈ W ↔ ∀ i, q.val (l i) = 0 := by
  obtain ⟨U,j,o,hj,v,t,w⟩ := Parameters.local_chart h b.dim b.param b.gen
  refine ⟨U,j,o,hj,v,t,?_,w⟩
  intro i
  simpa using w (D i.val) (fun _ : Fin 1 => b.slot i) (a i.val)
    (by simpa [Function.comp_def] using b.equation i)

theorem LocalBasis.axes [Finite ι] (h : IsComplexManifold R)
    (a : ∀ i, AnalyticSubset R (D i)) (b : LocalBasis D x d) : Nonempty (Axes D x) := by
  have hc : ∀ i, IsClosed (D i) := fun i => analytic_closed (a i)
  cases d with
  | zero =>
    let f := h.chart.patches x
    have u (i : through D x) : False := Fin.elim0 (b.slot i)
    let l : through D x ↪ Fin f.dim := ⟨fun i => (u i).elim,fun i => (u i).elim⟩
    exact axes_of_local hc f.i f.center f.atCenter l (fun i => (u i).elim)
  | succ n =>
    obtain ⟨U,j,o,hj,_,v,t,_⟩ := b.chart h a
    exact axes_of_local hc j o v b.slot t

theorem boundary_iff_basis [Finite ι] (D : ι → Set R.space) :
    Boundary D ↔ IsComplexManifold R ∧ (∀ i, AnalyticSubset R (D i)) ∧
      ∀ x, ∃ d, Nonempty (LocalBasis D x d) := by
  refine ⟨fun b => ⟨b.manifold,b.analytic,fun x => ?_⟩,?_⟩
  · obtain ⟨u⟩ := b.charts x
    exact ⟨_,u.basis⟩
  rintro ⟨h,a,c⟩
  apply of_axes h
  intro x
  obtain ⟨d,⟨b⟩⟩ := c x
  exact b.axes h a

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
