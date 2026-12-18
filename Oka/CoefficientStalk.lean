module

public import Oka.CoefficientLift

/-! A local coefficient field lifting analytic constants on the reduction, and finiteness at every order. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.CoefficientLift
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤) (p : Y) (b : Atlas B)

include c b in
theorem exists_section :
    ∃ t : ℂ →+* stalk S p,
      (∀ z, reduce D p (t z) = global B.R p (b.scalars z)) ∧
      (∀ z, StalkRing.eval D p (t z) = z) := by
  let _ := StalkRing.ring D p
  let _ := StalkRing.ring B.trivialThickening p
  have hn : IsNilpotent (RingHom.ker (reduce D p)) :=
    (kernel_fg D p).isNilpotent_iff_le_nilradical.mpr (fun x hx =>
      mem_nilradical.mpr (kernel_nil D p x hx))
  obtain ⟨t,h⟩ := lift ((StalkModule.constants c p).comp (algebraMap ℚ ℂ)) (reduce D p)
    (reduce_onto D p) hn ((global B.R p).comp b.scalars)
  refine ⟨t,h,fun z => ?_⟩
  rw [← eval_reduce,h,RingHom.comp_apply,global,eval_germ]
  exact b.ev_scalars z _

include b in
theorem finite_powers (t : ℂ →+* stalk S p) (e : ∀ z, StalkRing.eval D p (t z) = z) (n : ℕ) :
    let _ := StalkRing.ring D p
    let _ := t.toAlgebra
    Module.Finite ℂ (stalk S p ⧸ maximal D p ^ n) := by
  let _ := StalkRing.ring D p
  let _ := t.toAlgebra
  let _ := StalkRing.noetherian D b p
  refine JetLength.finite_powers (maximal D p) (StalkRing.eval D p) ?_ n
  intro x
  change t (StalkRing.eval D p x) * 1 - x ∈ maximal D p
  rw [mul_one,mem_maximal,map_sub,e,sub_self]
end Oka.Grauert.CoefficientLift
