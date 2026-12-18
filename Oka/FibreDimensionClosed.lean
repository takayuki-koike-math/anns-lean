module

public import Oka.FibreDimensionBase

/-! The local dimension of the fibre of a restricted map equals the ambient local dimension of its intersection with the closed locus. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}

open AnalyticDimension

def intersection (P Q : ClosedIdeal X) : ClosedIdeal X :=
  ⟨P.ideal ⊔ Q.ideal,P.finite.sup Q.finite⟩

theorem intersection_locus (P Q : ClosedIdeal X) :
    (intersection P Q).locus = P.locus ∩ Q.locus :=
  IdealFamily.zeros_sup X.T X.atlas _ _

def equations {E : Set X} (a : AnalyticSubset X.A E) : ClosedIdeal X :=
  ⟨Components.along X.T E,IdealFamily.analytic X.T X.atlas a⟩

theorem equations_locus {E : Set X} (a : AnalyticSubset X.A E) : (equations a).locus = E :=
  IdealFamily.zeros_along X.T a.closed

theorem closed_preimage (P : ClosedIdeal X) {E : Set X} (a : AnalyticSubset X.A E)
    (t : P.space) :
    localDim P.space.A (P.inclusion.base ⁻¹' E) t =
      localDim X.A (P.locus ∩ E) (P.inclusion.base t) := by
  let Q := equations a
  have q : Q.locus = E := equations_locus a
  rw [← q,← ClosedIdeal.inverse_locus,← intersection_locus,closed_dimension,closed_dimension]
  have e := quotient_onto _ (P.immersion.onto t) ((Q.inverse P.inclusion).ideal t)
  have k : Ideal.comap (P.inclusion.stalkMap t) ((Q.inverse P.inclusion).ideal t) =
      (intersection P Q).ideal (P.inclusion.base t) := by
    change Ideal.comap _ (Ideal.map (P.inclusion.stalkMap t) (Q.ideal (P.inclusion.base t))) =
      P.ideal _ ⊔ Q.ideal _
    rw [Ideal.comap_map_of_surjective' _ (P.immersion.onto t),P.kernel,sup_comm]
  rw [k] at e
  exact (ringKrullDim_eq_of_ringEquiv e.some).symm

theorem closed_map (P : ClosedIdeal X) (f : X ⟶ Y) (t : P.space) :
    dimension (P.inclusion ≫ f) t =
      localDim X.A (P.locus ∩ fibreSet f (P.inclusion.base t)) (P.inclusion.base t) :=
  closed_preimage P (analytic_set _ _) t

theorem bounded_closed (P : ClosedIdeal X) {E : Set X} (a : AnalyticSubset X.A E) (d : ℕ) :
    Bounded P.space.A (P.inclusion.base ⁻¹' E) d ↔ Bounded X.A (P.locus ∩ E) d := by
  constructor
  · rintro h x ⟨hx,t⟩
    let z : P.space := (⟨x,hx⟩ : P.locus)
    exact (closed_preimage P a z).symm.le.trans (h z t)
  intro h t ht
  exact (closed_preimage P a t).le.trans (h _ ⟨t.property,ht⟩)
end Oka.Grauert.AnalyticSpace.FibreDimension
