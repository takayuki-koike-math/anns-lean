module

public import Oka.TraceRestrictionZero

/-! Restriction of a global class to the actual fibre equals the proper-support comparison applied to its normalized Leray germ. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceRestriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase LerayBoundary
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable {C : ShortComplex (SheafOfModules.{0} R)} (e : C.ShortExact)
variable [T2Space X] (h : ProperSupport f M)

omit [T2Space X] in
theorem onto (q : ℕ) :
    Function.Surjective (vert (SupportTrace.row_exact σ c M) q) := by
  intro x
  have hz := Cartan.flasque_acyclic q (Godement.flasque (SupportTrace.scalars σ c) M)
  exact Sheaf.H.longSequence_exact₁ (under_exact (SupportTrace.row_exact σ c M)) x (hz.elim _ _) rfl

theorem comparison (q : ℕ) (x : (under M).H q) :
    SupportTrace.equiv σ c p M h q (atPoint σ c p M q x) = restrict f p M q x := by
  induction q generalizing M with
  | zero => exact zero σ c p M h x
  | succ q ih =>
    obtain ⟨y,rfl⟩ := onto σ c M q x
    rw [← boundary_point σ c p (SupportTrace.row_exact σ c M),SupportTrace.row_formula,
      ih,delta p (SupportTrace.row_exact σ c M)]

theorem inverse (q : ℕ) (x : (under M).H q) :
    (SupportTrace.equiv σ c p M h q).symm (restrict f p M q x) =
      atPoint σ c p M q x := by
  rw [← comparison σ c p M h,AddEquiv.symm_apply_apply]

theorem proper (k : IsProperMap f) (q : ℕ) (x : (under M).H q) :
    ProperBase.proper σ c p M k q (atPoint σ c p M q x) = restrict f p M q x := by
  have j : ProperSupport f M := properSupport_of_proper k M
  rw [← SupportTrace.agrees σ c p M j k,comparison σ c p M j]
end Oka.Grauert.TraceRestriction
