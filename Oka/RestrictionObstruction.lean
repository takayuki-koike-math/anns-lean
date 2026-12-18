module

public import Oka.RestrictionClasses

/-! The linear obstruction to extending a class from a closed reduced subspace. Its target is the cohomology of the actual kernel of the restriction unit. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components Serre
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}
variable [T2Space Y] (h : IsClosed E) (M) (q : ℕ)

omit [T2Space Y] in
include h in
theorem row : (Generation.kernelRow (unit D c M E)).ShortExact := by
  have := epi_unit D c h M
  exact Generation.kernel_exact

def obstruction :
    let _ := complexModule (inducedScalars D c E) (sheaf D c M E) q
    let _ := complexModule c (kernel (unit D c M E)) (q+1)
    (under (sheaf D c M E)).H q →ₗ[ℂ] (under (kernel (unit D c M E))).H (q+1) := by
  let _ := complexModule (inducedScalars D c E) (sheaf D c M E) q
  let _ := complexModule c (kernel (unit D c M E)) (q+1)
  let _ := complexModule c (push (map D E) (sheaf D c M E)) q
  let δ := Sheaf.H.δ (under_exact (row D c M h)) q (q+1) rfl
  let e := cohomology D c h (sheaf D c M E) q
  refine { δ.comp e.toAddEquiv.toAddMonoidHom with map_smul' := ?_ }
  intro a x
  change δ (e (a • x)) = _
  rw [map_smul]
  exact delta_smul (c a) (row D c M h) q _

theorem extends_iff (x : (under (sheaf D c M E)).H q) :
    obstruction D c M h q x = 0 ↔ ∃ y, classes D c M h q y = x := by
  let e := cohomology D c h (sheaf D c M E) q
  have k := FiniteComparison.delta_iff (under_exact (row D c M h)) (n := q) (e x)
  refine k.trans (exists_congr fun y => ?_)
  change linearMap c q (unit D c M E) y = e x ↔ _
  rw [← classes_apply]
  exact e.injective.eq_iff

theorem classes_surjective
    (t : Subsingleton ((under (kernel (unit D c M E))).H (q+1))) :
    Function.Surjective (classes D c M h q) :=
  fun x => (extends_iff D c M h q x).mp (t.elim _ _)
end Oka.Grauert.Restriction


