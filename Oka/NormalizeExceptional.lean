module

public import Oka.NormalizeDefect

/-! The support of the coherent quotient of weak by holomorphic functions is the analytic non-normal locus. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {E : Set X}
variable {R : Type} [Ring R] {l : Filter V}

/-- The non-normal locus, defined purely in terms of analytic extension. -/
def exceptional (A : Functions X) : Set X := {p | ¬ NormalAt A p}

theorem regular_normal (h : p ∈ reg A) : NormalAt A p :=
  fun f hf => ⟨f,hf.hol h,EventuallyEq.rfl⟩

theorem dense_normal (a : Atlas A) : Dense (exceptional A)ᶜ :=
  (dense_reg a).mono fun _ h e => e (regular_normal h)

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

theorem coherent_defect (a : Atlas A) : Coherent A.R (defect A) :=
  cokernel_coherent (unitMap A) a.coherent.1 (coherent a)

theorem off_defect (a : Atlas A) :
    p ∉ moduleSupport (defect A) ↔ NormalAt A p :=
  (cokernel_off (unitMap A) (coherent a).1).trans
    (unitMap_surjective.trans (normalAt_iff_surjective a).symm)

theorem defect_support (a : Atlas A) : moduleSupport (defect A) = exceptional A := by
  ext x
  change x ∈ moduleSupport (defect A) ↔ ¬ NormalAt A x
  rw [← off_defect a,not_not]

theorem exceptional_analytic (a : Atlas A) : AnalyticSubset A (exceptional A) := by
  rw [← defect_support a]
  exact support_analytic a (coherent_defect a)

theorem normal_open (a : Atlas A) : IsOpen {p | NormalAt A p} := by
  have t : {p | NormalAt A p} = (exceptional A)ᶜ := by
    ext x
    exact not_not.symm
  rw [t]
  exact (exceptional_analytic a).closed.isOpen_compl
end Oka.Grauert.Normalize
