module

public import Oka.TraceScalarLaws

/-! Scalar actions from every ambient open containing the subspace, directly on sheaf cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceScalar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan CompactTrace
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {U V W D : Opens X} {Z : Set X}
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable (i : Z ⊆ D) (a : Coeff R D)

abbrev group (Z : Set X) (M : SheafOfModules.{0} R) (q : ℕ) :=
  (CompactTrace.inv Z (under M)).H q

def endomorphism (q : ℕ) : group Z M q →+ group Z M q :=
  Sheaf.H.map (actionOn M i a) q

abbrev moduleOn (M : SheafOfModules.{0} R) (i : Z ⊆ D) (q : ℕ) : Module (Coeff R D) (group Z M q) where
  smul a := endomorphism M i a q
  one_smul x := by
    change Sheaf.H.map (actionOn M i 1) q x = _
    rw [one,Sheaf.H.map_id_apply]
  mul_smul a b x := by
    change Sheaf.H.map (actionOn M i (a*b)) q x = _
    rw [mul,Sheaf.H.map_comp_apply]
    rfl
  smul_zero a := map_zero (endomorphism M i a q)
  smul_add a x y := map_add (endomorphism M i a q) x y
  add_smul a b x := by
    change Sheaf.H.map (actionOn M i (a+b)) q x = _
    rw [add,Sheaf.H.map_add_apply]
    rfl
  zero_smul x := by
    have e := Sheaf.H.map_add_apply (actionOn M i 0) (actionOn M i 0) x
    rw [← add,add_zero] at e
    exact add_eq_left.mp e.symm

theorem res_smul (q : ℕ) (j : U ≤ D) (k : Z ⊆ U) (x : group Z M q) :
    let _ := moduleOn M i q
    let _ := moduleOn M k q
    ρ R j a • x = a • x :=
  congrArg (fun v => Sheaf.H.map v q x) (TraceScalar.restrict M i a j k)

variable {M}
theorem linear (v : M ⟶ N) (q : ℕ) (x : group Z M q) :
    Sheaf.H.map (coefficientMap Z v) q (endomorphism M i a q x) =
      endomorphism N i a q (Sheaf.H.map (coefficientMap Z v) q x) := by
  unfold endomorphism
  rw [← Sheaf.H.map_comp_apply,← Sheaf.H.map_comp_apply,natural]
end Oka.Grauert.TraceScalar
