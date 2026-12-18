module

public import Oka.TraceIdealDescent

/-! Surjectivity and injectivity of the canonical reduction map have separate descriptions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceIdeal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily CompactTrace TraceScalar
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}
variable {K : Ideal (Coeff S ⊤)}

section Algebra
variable {A H K : Type} [Ring A] [AddCommGroup H] [AddCommGroup K] [Module A H] [Module A K]
variable (B : Submodule A H) (a : H →ₗ[A] K) (h : B ≤ LinearMap.ker a)

theorem lift_onto :
    Function.Surjective (B.liftQ a h) ↔ Function.Surjective a := by
  constructor
  · intro t y
    obtain ⟨z,hz⟩ := t y
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨x,hz⟩
  intro t y
  obtain ⟨x,rfl⟩ := t y
  exact ⟨Submodule.Quotient.mk x,rfl⟩

theorem lift_injective :
    Function.Injective (B.liftQ a h) ↔ LinearMap.ker a = B := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro t
    refine le_antisymm ?_ h
    intro x hx
    exact (Submodule.Quotient.mk_eq_zero B).mp (t _ (LinearMap.mem_ker.mp hx))
  intro e y
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  intro hx
  rw [Submodule.Quotient.mk_eq_zero,← e]
  exact LinearMap.mem_ker.mpr hx
end Algebra

theorem onto (h : KillsOver u p d P v) :
    let _ := TraceGerm.moduleAt u.σ p M q
    let _ := TraceGerm.moduleAt u.σ p N q
    Function.Surjective (comparison u q p d h) ↔ Function.Surjective (rightMap f p v q) :=
  let _ := TraceGerm.moduleAt u.σ p M q
  let _ := TraceGerm.moduleAt u.σ p N q
  lift_onto _ (TraceGerm.map u.σ p q v) (subset u q p d h)

theorem bijective (h : KillsOver u p d P v) :
    let _ := TraceGerm.moduleAt u.σ p M q
    let _ := TraceGerm.moduleAt u.σ p N q
    Function.Bijective (comparison u q p d h) ↔ TraceChange.Reduces u.σ p q (P p) v :=
  let _ := TraceGerm.moduleAt u.σ p M q
  let _ := TraceGerm.moduleAt u.σ p N q
  (and_comm.trans (and_congr (lift_onto _ (TraceGerm.map u.σ p q v) (subset u q p d h))
    (lift_injective _ (TraceGerm.map u.σ p q v) (subset u q p d h))))
end Oka.Grauert.TraceIdeal
