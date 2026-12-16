module

public import Oka.CohomologyScalars
public import Oka.FiniteComparisonCohomology

/-! Scalar action on cohomology after an additive functor on abelian sheaves, by functoriality of the endomorphisms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedSupport
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {F G : AbSheaf X} {f : TopCat.of X ⟶ TopCat.of Y}
open Serre
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (J : AbSheaf Y ⥤ AbSheaf X) [J.Additive] (M : SheafOfModules.{0} R)
variable (q : ℕ)


abbrev scalarAction : Module (Coeff R ⊤) ((J.obj (under M)).H q) where
  smul a x := Sheaf.H.map (J.map (mult M a)) q x
  one_smul x := by
    change Sheaf.H.map (J.map (mult M 1)) q x = _
    rw [mult_one,J.map_id,Sheaf.H.map_id_apply]
  mul_smul a b x := by
    change Sheaf.H.map (J.map (mult M (a*b))) q x = _
    rw [mult_mul,J.map_comp,Sheaf.H.map_comp_apply]
    rfl
  smul_zero a := map_zero _
  smul_add a x y := map_add _ x y
  add_smul a b x := by
    change Sheaf.H.map (J.map (mult M (a+b))) q x = _
    rw [mult_add,J.map_add,Sheaf.H.map_add_apply]
    rfl
  zero_smul x := by
    have e := Sheaf.H.map_add_apply (J.map (mult M 0)) (J.map (mult M 0)) x
    rw [← J.map_add,← mult_add,add_zero] at e
    exact add_eq_left.mp e.symm

abbrev scalars (c : ℂ →+* Coeff R ⊤) : Module ℂ ((J.obj (under M)).H q) :=
  let _ := scalarAction J M q
  Module.compHom _ c

variable {M} {N : SheafOfModules.{0} R}

def induced (c : ℂ →+* Coeff R ⊤) (a : M ⟶ N) :
    let _ := scalars J M q c
    let _ := scalars J N q c
    (J.obj (under M)).H q →ₗ[ℂ] (J.obj (under N)).H q := by
  let _ := scalars J M q c
  let _ := scalars J N q c
  let b := (SheafOfModules.toSheaf R).map a
  refine { Sheaf.H.map (J.map b) q with map_smul' := ?_ }
  intro r x
  change Sheaf.H.map (J.map b) q (Sheaf.H.map (J.map (mult M (c r))) q x) =
    Sheaf.H.map (J.map (mult N (c r))) q (Sheaf.H.map (J.map b) q x)
  rw [← Sheaf.H.map_comp_apply,← Sheaf.H.map_comp_apply,← J.map_comp,← J.map_comp,
    mult_natural]

end Oka.Grauert.ClosedSupport
