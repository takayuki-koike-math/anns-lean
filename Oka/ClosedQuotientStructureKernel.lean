module

public import Oka.ClosedQuotientStructure
public import Oka.IdealSteinUnit

/-! Sectionwise equality of the defining ideal with the kernel and exactness before any coherence hypothesis. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing IdealFamily
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (F : ∀ y : Y, Ideal (stalk S y))
variable {U V W : Opens Y} {y : Y} {E : Set Y}
variable {P Q L : Opens E} {p : E} {I J : Type}
variable (c : ℂ →+* Coeff S ⊤)

theorem project_ideal (a : Coeff S U) :
    project D F (zeros F) U a = 0 ↔
      a ∈ (idealSheaf c F).obj (op U) := by
  rw [project_zero]
  change _ ↔ ∀ (y : Y) (hy : y ∈ U),
    ComplexStalk.germ c (SheafOfModules.unit S) hy a ∈ asPart c F y
  have t (y : Y) (hy : y ∈ U) :
      ComplexStalk.germ c (SheafOfModules.unit S) hy a ∈ asPart c F y ↔ germ S hy a ∈ F y := by
    have m := mem_part c (P := F) (germ S hy a)
    rw [Nullstellensatz.unitEquiv_germ c hy a] at m
    exact m
  constructor
  · intro k y hy
    apply (t y hy).mpr
    by_cases z : y ∈ zeros F
    · exact k y hy z
    have e : F y = ⊤ := not_not.mp z
    rw [e]
    trivial
  exact fun k y hy _ => (t y hy).mp (k y hy)

theorem structure_zero :
    (idealSheaf c F).ι ≫ structureMap D F (zeros F) = 0 := by
  ext U a
  change project D F (zeros F) U.unop a.val = 0
  exact (project_ideal D F c _).mpr a.property

theorem structure_exact :
    (ShortComplex.mk _ _ (structure_zero D F c)).Exact := by
  apply (Transfer.exact_iff _).mpr
  intro U a e y hy
  have t := (project_ideal D F c (U := U) a).mp e
  refine ⟨U,le_rfl,hy,⟨a,t⟩,?_⟩
  exact (rst_id (SheafOfModules.unit S) a).symm
end Oka.Grauert.ClosedQuotient
