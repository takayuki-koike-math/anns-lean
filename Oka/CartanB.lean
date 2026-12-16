module

public import Oka.FrameSeries
public import Oka.CartanExtension
public import Oka.SecondCoherence

/-! Cartan's Theorem B on open polydiscs and extension from closed analytic subsets.
Cohomology is the derived-functor cohomology of the underlying abelian sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
open AnalyticSheaf
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Opens V} {R : Axes V} {K A B : Set V} {U W : Opens D} {F : AbSheaf D}
variable {ι : Type} [Fintype ι] {c : ι → ℂ} {r : ι → ℝ}


/-- An exhaustion by compact convex coordinate bricks suffices. -/
theorem theoremB (E : Exhaustion R D)
    {M : SheafOfModules.{0} (structureSheaf (E := V) D)}
    (hM : Coherent (structureSheaf (E := V) D) M) {q : ℕ} (hq : 0 < q) :
    Subsingleton (((SheafOfModules.toSheaf _).obj M).H q) := by
  cases q with
  | zero => exact (Nat.lt_irrefl _ hq).elim
  | succ n => exact Sec.vanish E hM n

theorem poly_theoremB (e : V ≃L[ℂ] (ι → ℂ)) {M : Sec.Mod (poly e c r)}
    (hM : Coherent (Sec.OX (poly e c r)) M) {q : ℕ} (hq : 0 < q) :
    Subsingleton (((SheafOfModules.toSheaf _).obj M).H q) :=
  theoremB (polyExhaustion e c r) hM hq

/-- Cartan B for every coherent analytic module on a finite-dimensional open polydisc. -/
theorem polydisc_theoremB {M : Sec.Mod (polydisc c r)}
    (hM : Coherent (Sec.OX (polydisc c r)) M) {q : ℕ} (hq : 0 < q) :
    Subsingleton (((SheafOfModules.toSheaf _).obj M).H q) :=
  poly_theoremB _ hM hq

theorem bidisc_theoremB {a b : ℝ} {M : Sec.Mod (bidisc a b)}
    (hM : Coherent (Sec.OX (bidisc a b)) M) {q : ℕ} (hq : 0 < q) :
    Subsingleton (((SheafOfModules.toSheaf _).obj M).H q) :=
  poly_theoremB _ hM hq

theorem affine_theoremB {M : Sec.Mod (⊤ : Opens V)}
    (hM : Coherent (Sec.OX (⊤ : Opens V)) M) {q : ℕ} (hq : 0 < q) :
    Subsingleton (((SheafOfModules.toSheaf _).obj M).H q) :=
  theoremB (wholeExhaustion (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv) hM hq

variable {Z : Set D} {f : V → ℂ}

theorem closed_analytic_vanishing (E : Exhaustion R D) (hZ : IsClosed Z)
    (ha : LocallyAnalytic (E := V) D Z) {q : ℕ} (hq : 0 < q) :
    Subsingleton ((I D Z).H q) :=
  theoremB E (idealSheaf_coherent D Z hZ ha) hq

theorem closed_analytic_restriction (E : Exhaustion R D) (hZ : IsClosed Z)
    (ha : LocallyAnalytic (E := V) D Z) :
    Function.Surjective (toSubset (E := V) D Z ⊤) :=
  restriction_surjective (closed_analytic_vanishing E hZ ha Nat.one_pos)

theorem closed_analytic_extension (E : Exhaustion R D) (hZ : IsClosed Z)
    (ha : LocallyAnalytic (E := V) D Z)
    (hf : LocallyHolomorphicOnSubset V (ambientSubset D Z) f) :
    ∃ F : V → ℂ, AnalyticOnNhd ℂ F D ∧ EqOn F f (ambientSubset D Z) :=
  extension_of_vanishing hZ (closed_analytic_vanishing E hZ ha Nat.one_pos) hf

theorem polydisc_analytic_extension {Z : Set (polydisc c r)} {f : (ι → ℂ) → ℂ}
    (hZ : IsClosed Z) (ha : LocallyAnalytic (E := ι → ℂ) (polydisc c r) Z)
    (hf : LocallyHolomorphicOnSubset (ι → ℂ) (ambientSubset (polydisc c r) Z) f) :
    ∃ F : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ F (polydisc c r) ∧
      EqOn F f (ambientSubset (polydisc c r) Z) :=
  closed_analytic_extension (polyExhaustion _ _ _) hZ ha hf

theorem affine_analytic_extension {Z : Set (⊤ : Opens V)} (hZ : IsClosed Z)
    (ha : LocallyAnalytic (E := V) ⊤ Z)
    (hf : LocallyHolomorphicOnSubset V (ambientSubset ⊤ Z) f) :
    ∃ F : V → ℂ, AnalyticOnNhd ℂ F univ ∧ EqOn F f (ambientSubset ⊤ Z) :=
  closed_analytic_extension
    (wholeExhaustion (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv) hZ ha hf

end Oka.Cartan
