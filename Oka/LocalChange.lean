module

public import Oka.LocalFiltration
public import Oka.LocalFibreExcision

/-! The comparison from the actual local-ring jet to cohomology of the infinitesimal fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalAdic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
open Locality
variable {I : Ideal (stalk S p)} (P : Equations S p I)

variable [T2Space X] [T1Space Y] (a : Atlas A) (hp : P.closedAt D)


theorem specialize_apply (n : ℕ) (v : E u q c p M) :
    specialize u M q c p P a hp n v = excision u M q c p P a hp n
      (toCut (openLift u P.U) q (subScalars P.U c) P.x (localSource (f := f) M P.U) (mixed P.list n) (germOpen u M q c p P v)) := rfl

theorem specialize_zero (n : ℕ) (v : E u q c p M) :
    specialize u M q c p P a hp n v = 0 ↔
      toCut (openLift u P.U) q (subScalars P.U c) P.x (localSource (f := f) M P.U) (mixed P.list n) (germOpen u M q c p P v) = 0 := by
  rw [specialize_apply,map_eq_zero_iff _ (excision u M q c p P a hp n).injective]

theorem transition_specialize (k n : ℕ) (v : E u q c p M) :
    transition u M q c p P k n (specialize u M q c p P a hp (k+n) v) =
      specialize u M q c p P a hp n v := by
  rw [← onFibre_into,← onFibre_into]
  exact (onFibre u M q c p P a hp (toCompletion u M q c p I v)).property k n

theorem filtration_le (n : ℕ) :
    filtration u M q c p I n ≤ (specialize u M q c p P a hp n).ker :=
  fun v h => (specialize_zero u M q c p P a hp n v).mpr (killed_by_filtration u M q c p P n v h)

def change (n : ℕ) : jet u M q c p I n →ₗ[ℂ] ↥(cohomology u M q c p P n) :=
  Submodule.liftQ _ _ (filtration_le u M q c p P a hp n)

theorem change_mk (n : ℕ) (v : E u q c p M) :
    change u M q c p P a hp n (Submodule.Quotient.mk v) = specialize u M q c p P a hp n v := rfl

theorem change_range (n : ℕ) :
    (change u M q c p P a hp n).range = (specialize u M q c p P a hp n).range := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨z,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨Submodule.Quotient.mk z,rfl⟩

end Oka.Grauert.LocalAdic
