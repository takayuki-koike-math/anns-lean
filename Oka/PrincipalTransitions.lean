module

public import Oka.PrincipalImage

/-! Transition maps for the sheaf image of a principal power. Multiplication is always epic onto the next image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Principal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cartan Parameter
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable (T : Thickening R A) (M : SheafOfModules.{0} R) (s : Coeff R ⊤)
variable {a b d : Coeff R ⊤} {U V W : Opens X} {x : X}


variable (e : a = b*d)

/-- For a=b·d, the inclusion of aM into bM. -/
def down (e : a = b*d) : P T M a ⟶ P T M b :=
  kernel.lift _ (inc T M a) (by
    rw [← cancel_epi (onto T M a),← Category.assoc,onto_inc,comp_zero,
      e,T.comm b d,times_mul,Category.assoc,cokernel.condition,comp_zero])

@[reassoc (attr := simp)]
theorem down_inc : down T M e ≫ inc T M b = inc T M a :=
  kernel.lift_ι _ _ _

/-- Multiplication by d as an epimorphism bM → bdM. -/
def up (e : a = b*d) : P T M b ⟶ P T M a :=
  kernel.lift _ (inc T M b ≫ times T M d) (by
    rw [← cancel_epi (onto T M b),← Category.assoc,← Category.assoc,onto_inc,
      ← times_mul,← e,cokernel.condition,comp_zero])

@[reassoc (attr := simp)]
theorem up_inc : up T M e ≫ inc T M a = inc T M b ≫ times T M d :=
  kernel.lift_ι _ _ _

@[reassoc (attr := simp)]
theorem onto_up : onto T M b ≫ up T M e = onto T M a := by
  rw [← cancel_mono (inc T M a),Category.assoc,up_inc,← Category.assoc,
    onto_inc,← times_mul,← e,onto_inc]

instance up_epi : Epi (up T M e) := epi_of_epi_fac (onto_up T M e)

theorem up_down : up T M e ≫ down T M e = times T (P T M b) d := by
  rw [← cancel_mono (inc T M b),Category.assoc,down_inc,up_inc,natural]

theorem down_up : down T M e ≫ up T M e = times T (P T M a) d := by
  rw [← cancel_mono (inc T M a),Category.assoc,up_inc,← Category.assoc,down_inc,natural]

end Oka.Grauert.Principal
