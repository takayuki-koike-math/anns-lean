module

public import Oka.CohomologyRowSupport

/-! The supports of both neighbouring terms remain locally finite for every complex shape, even at its endpoints. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 290000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {ι α : Type} {c : ComplexShape ι} {H : Y → α}
variable {K L : HomologicalComplex (SheafOfModules.{0} X.R) c}
variable {x : X} {y : Y} {z : Z} {q : ℕ}
attribute [local instance] Projection.pull_additive Projection.image_additive

theorem locally_finite_prev {R : ι → Set Y} (c : ComplexShape ι) (u : LocallyFinite R) :
    LocallyFinite (fun r => R (c.prev r)) := by
  intro y
  obtain ⟨U,a,e⟩ := u y
  refine ⟨U,a,(e.union (e.image c.next)).subset ?_⟩
  intro r h
  by_cases b : c.Rel (c.prev r) r
  · exact Or.inr ⟨c.prev r,h,c.next_eq' b⟩
  · exact Or.inl (by rw [← c.prev_eq_self r b]; exact h)

theorem locally_finite_next {R : ι → Set Y} (c : ComplexShape ι) (u : LocallyFinite R) :
    LocallyFinite (fun r => R (c.next r)) := by
  intro y
  obtain ⟨U,a,e⟩ := u y
  refine ⟨U,a,(e.union (e.image c.prev)).subset ?_⟩
  intro r h
  by_cases b : c.Rel r (c.next r)
  · exact Or.inr ⟨c.next r,h,c.prev_eq' b⟩
  · exact Or.inl (by rw [← c.next_eq_self r b]; exact h)

theorem ProperTerms.general (t : ProperTerms f K) :
    General Y (fun _ k z => ∀ r, AdaptedAt f (K.sc r).f k z ∧ AdaptedAt f (K.sc r).g k z) := by
  have l := FibreMap.general_family (fun r => (K.sc r).f) (fun r => t.proper (c.prev r))
    (fun r => t.coherent (c.prev r)) t.proper t.coherent
    (locally_finite_prev c t.locally_finite) t.locally_finite
  have u := FibreMap.general_family (fun r => (K.sc r).g) t.proper t.coherent
    (fun r => t.proper (c.next r)) (fun r => t.coherent (c.next r))
    t.locally_finite (locally_finite_next c t.locally_finite)
  exact (l.and u).mono fun _ _ _ b r => ⟨b.1 r,b.2 r⟩
end Oka.Grauert.AnalyticSpace.Cohomology.Row
