module

public import Oka.CohomologyDoubleCharacteristic

/-! Termwise relative flatness implies local constancy of the Euler characteristic of the iterated homologies. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Double
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 90000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap HomologicalComplex Row
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {ι α : Type} {c : ComplexShape ι} {H : Y → α}
variable {τ : Type} {d : ComplexShape τ}
variable {A B : HomologicalComplex (HomologicalComplex (SheafOfModules.{0} X.R) c) d}
variable {x : X} {y : Y} {z : Z} {q : ℕ}
attribute [local instance] Projection.pull_additive Projection.image_additive
variable {K : HomologicalComplex (SheafOfModules.{0} X.R) c}
variable {P : Finset τ} {R : Finset ι} {Q : Finset ℕ}
variable {u : τ → ℤ} {w : ι → ℤ}

variable (t : ProperFamily f A.X) (l : Alternates d u) (h : Alternates c w)
include t l h

theorem near (y : Y) :
    ∃ (P : Finset τ) (R : Finset ι), ∀ᶠ z in 𝓝 y,
      characteristic f A u w z =
        ∑ p ∈ P, u p * ∑ r ∈ R, w r * Perfect.euler (dimension f ((A.X p).X r)) z := by
  obtain ⟨P,R,Q,e⟩ := local_box t y
  exact ⟨P,R,e.mono fun _ g => euler_formula t l h g⟩

variable (fl : ∀ p r x, RegularSequence.FlatOver f.lift ((A.X p).X r) X.scalars x)
include fl

theorem flat_euler : IsLocallyConstant (characteristic f A u w) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  obtain ⟨P,R,e⟩ := near t l h y
  have a : ∀ᶠ z in 𝓝 y, ∀ p ∈ P, ∀ r ∈ R,
      Perfect.euler (dimension f ((A.X p).X r)) z =
        Perfect.euler (dimension f ((A.X p).X r)) y :=
    P.eventually_all.mpr fun p _ => R.eventually_all.mpr fun r _ =>
      (IsLocallyConstant.iff_eventually_eq _).mp
        (Cohomology.euler f _ ((t.term p).proper r) ((t.term p).coherent r) (fl p r)) y
  filter_upwards [e,a] with z g v
  rw [g,e.self_of_nhds]
  refine Finset.sum_congr rfl fun p hp => congrArg (u p * ·) ?_
  exact Finset.sum_congr rfl fun r hr => congrArg (w r * ·) (v p hp r hr)

theorem flat_connected [PreconnectedSpace Y] (y z : Y) :
    characteristic f A u w y = characteristic f A u w z :=
  (flat_euler t l h fl).apply_eq_of_preconnectedSpace y z
end Oka.Grauert.AnalyticSpace.Cohomology.Double
