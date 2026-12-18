module

public import Oka.CurveFormalNumbers

/-! The comparison is invertible exactly when all first-order classes lift compatibly to every order. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Thickening Cartan Serre Parameter
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {T : Thickening R A} {g : Map A B f}
variable (c : Coordinate B) (u : Layers.Lift T (unthick B) g)
variable (M : SheafOfModules.{0} R) (q : ℕ) (a : Atlas A)
variable (h : ∀ p, Regular u M (c.parameter p))
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (hf : ProperSupport f M) (hM : Coherent R M)


open FormalFibre

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
include h in
theorem onto_restriction (p : Y) (e : FibreComparison c u M q a p) (k n : ℕ) :
    Function.Surjective (restriction c u M q p k n) := by
  have hi := (bijective_iff c u M q a h p).mp ((comparison_equiv c u M q a h p).mp e)
  have hs := power_injective c hi n
  rw [← mult_pow] at hs
  have hb := (criterion u M _ q c.atlas.scalars p a (c.only p) (h p) n).mpr hs
  apply LinearMap.range_eq_top.mp
  apply top_unique
  exact (LinearMap.range_eq_top.mpr hb.2).ge.trans
    ((range_le u M _ q c.atlas.scalars p a (c.only p) n).trans (extendable_le _ _ _ _ _ _ k n))

include a h hf hM

theorem first_order_test (p : Y) :
    FibreComparison c u M q a p ↔ ∀ k, Function.Surjective (restriction c u M q p k 1) := by
  refine ⟨fun e k => onto_restriction c u M q a h p e k 1,fun e => ?_⟩
  let _ := c.model.embedding.t2Space
  let _ := c.embedding.locallyCompactSpace
  let _ := c.model.embedding.secondCountableTopology
  obtain ⟨k,hk⟩ := FormalFibre.stabilized_range u M _ q c.atlas.scalars p a (c.only p)
    c.atlas hf hM
  apply (comparison_complete c u M q a h p).mpr
  refine ⟨(exact_level u M _ q c.atlas.scalars p a (c.only p) (h p) 1).inj,?_⟩
  rw [← LinearMap.range_eq_top,← hk 1]
  exact LinearMap.range_eq_top.mpr (e k)

theorem onto_iff_free (p : Y) :
    (∀ k n, Function.Surjective (restriction c u M q p k n)) ↔
      ∃ r, FreeNear (Parameter.image u M (q+1)) p r := by
  rw [← actual_comparison c u M q a h hf hM p]
  exact ⟨fun e => (first_order_test c u M q a h hf hM p).mpr (fun k => e k 1),
    fun e => onto_restriction c u M q a h p e⟩

theorem comparison_iff_extension (p : Y) :
    FibreComparison c u M q a p ↔
      ∀ x : level u M (c.parameter p) q c.atlas.scalars p 1,
        ∃ y : sections u M (c.parameter p) q c.atlas.scalars p, y.val 1 = x := by
  refine ⟨fun e x => ?_,fun e => ?_⟩
  · have hs := ((comparison_complete c u M q a h p).mp e).2
    exact (mem_extendable _ _ _ _ _ _ _ _).mp
      (range_le u M _ q c.atlas.scalars p a (c.only p) 1 (hs x))
  · apply (first_order_test c u M q a h hf hM p).mpr
    intro k x
    obtain ⟨y,rfl⟩ := e x
    exact ⟨_,y.property k 1⟩

end Oka.Grauert.Curve
