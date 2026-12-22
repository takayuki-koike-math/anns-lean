module

public import ANNS.ChapterIII.OkaAnalyticSpace
public import ANNS.ChapterIII.SteinSpaceCriterion
public import ANNS.ChapterIII.CartanSerreHausdorff
public import Oka.LerayModification

/-! # ANNS III.2.175, 181. Finiteness of coherent cohomology and a criterion for a proper map -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open ThickModel CartanSerre
open Oka.Grauert.Leray (FiniteH FiniteOn)
variable {M : SheafOfModules.{0} (structureSheaf R)} {E : Set T.space}

/-- Degree q finiteness on the derived functor of II.3.61. -/
def FiniteDegree (R : LocRingSpC) (q : ℕ) : Prop :=
  ∀ M : SheafOfModules.{0} (structureSheaf R), Coherent M →
    let _ := scalarModule M R.scalar q
    FiniteDimensional ℂ (cohomology R M q)

theorem finite_iff (q : ℕ) :
    FiniteDegree R q ↔ FiniteOn (R := structureSheaf R) R.scalar univ q := by
  constructor
  · intro d M _ m
    let _ := scalarModule M R.scalar q
    let _ := Oka.Grauert.Serre.complexModule R.scalar M q
    have := d M ((coherent_iff_oka M).mpr m)
    exact Module.Finite.equiv (linearComparison M R.scalar q)
  · intro d M m
    let _ := scalarModule M R.scalar q
    let _ := Oka.Grauert.Serre.complexModule R.scalar M q
    have : FiniteDimensional ℂ (((SheafOfModules.toSheaf _).obj M).H q) :=
      d M (subset_univ _) ((coherent_iff_oka M).mp m)
    exact Module.Finite.equiv (linearComparison M R.scalar q).symm

theorem criterion (h : IsComplexSpace R) (k : IsComplexSpace T) (s : SteinSpace T)
    (f : R ⟶ T) (t : IsProperMap f.val.base) :
    (∀ q : ℕ, 0 < q → FiniteDegree R q) ↔
      {y : T.space | (f.val.base ⁻¹' {y}).Infinite}.Finite := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  let := k.hausdorff
  let := k.countable
  let := remark_2_30 k
  let g := OkaSpace.holomorphic h k f
  have w := Oka.Grauert.Leray.finite_criterion (atlas h) (atlas k) g.hol (s.oka k)
    g.lift T.scalar (compatible_scalars k) t
  have u : (Oka.Transfer.pull g.lift.σ ⊤).comp T.scalar = R.scalar :=
    RingHom.ext ((Oka.Grauert.AnalyticChart.preserves_iff g.lift).mp g.linear)
  rw [u] at w
  exact (forall_congr' fun q => imp_congr_right fun _ => finite_iff q).trans w

theorem finite_hausdorff (h : IsComplexSpace R) (k : IsComplexSpace T)
    (s : SteinSpace T) (f : R ⟶ T) (t : IsProperMap f.val.base)
    (e : E.Finite) (b : ∀ y ∉ E, (f.val.base ⁻¹' {y}).Finite)
    (m : Coherent M) {q : ℕ} (hq : 0 < q) :
    let _ := scalarModule M R.scalar q
    let _ := CartanSerre.topology M q
    FiniteDimensional ℂ (cohomology R M q) ∧ T2Space (cohomology R M q) := by
  have d := (criterion h k s f t).mpr (e.subset fun y hy =>
    Classical.byContradiction fun r => hy (b y r)) q hq
  let _ := scalarModule M R.scalar q
  let v := d M m
  exact ⟨v, module_hausdorff _⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction


