module

public import Oka.AnalyticSpaceClosedFactor
public import Oka.AnalyticSpaceGrauert
public import Oka.AnnihilatorLocal
public import Oka.GrauertDegreeZero

/-! The ideal of the analytic image is the annihilator of the direct image of the full structure sheaf. Its local equations follow from Grauert's theorem. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart StalkModule


namespace ProperImage
variable {W X Y Z : AnalyticSpace}
variable (f : X ⟶ Y) {y : Y} {U V : Opens Y}

abbrev directStructure := push f.lift.σ (SheafOfModules.unit X.R)

abbrev equations : IdealFamily.Ideals Y.R :=
  StalkAnnihilator.atPoint Y.scalars (directStructure f)

theorem coherent (h : IsProperMap f.base) : Coherent Y.R (directStructure f) :=
  coherent_via_iso (zeroth f.lift.σ _).symm (structure_image f h 0)

def ideal (h : IsProperMap f.base) : ClosedIdeal Y :=
  ⟨equations f,StalkAnnihilator.equations Y.T Y.scalars (coherent f h)⟩

theorem annihilates (h : y ∈ U) (s : Coeff Y.R U)
    (k : pull f.lift.σ U s = 0) : StalkRing.germ Y.R h s ∈ equations f y := by
  apply (StalkAnnihilator.mem_iff Y.scalars _).mpr
  intro u
  obtain ⟨V,i,hv,t,rfl⟩ := ComplexStalk.repr u h
  rw [← StalkRing.restrict Y.R i hv,act_germ]
  let z : Coeff X.R (pre f.base V) := t
  change ComplexStalk.germ Y.scalars (directStructure f) hv
    (pull f.lift.σ V (ρ Y.R i s) * z) = 0
  rw [← pull_res f.lift.σ i,k,map_zero,zero_mul]
  exact ComplexStalk.at_zero _ _

theorem vanishes (h : y ∈ U) (s : Coeff Y.R U)
    (k : StalkRing.germ Y.R h s ∈ equations f y) :
    ∃ (V : Opens Y) (i : V ≤ U), y ∈ V ∧ pull f.lift.σ V (ρ Y.R i s) = 0 := by
  have e := (StalkAnnihilator.mem_iff Y.scalars _).mp k
    (ComplexStalk.germ Y.scalars (directStructure f) h (1 : Coeff X.R (pre f.base U)))
  rw [act_germ] at e
  change ComplexStalk.germ Y.scalars (directStructure f) h
    (pull f.lift.σ U s * (1 : Coeff X.R (pre f.base U))) = 0 at e
  rw [mul_one] at e
  obtain ⟨V,hv,i,h0⟩ := ComplexStalk.vanishes e
  exact ⟨V,i,hv,(pull_res f.lift.σ i s).symm.trans h0⟩

theorem mem_iff (h : y ∈ U) (s : Coeff Y.R U) :
    StalkRing.germ Y.R h s ∈ equations f y ↔
      ∃ (V : Opens Y) (i : V ≤ U), y ∈ V ∧ pull f.lift.σ V (ρ Y.R i s) = 0 := by
  refine ⟨vanishes f h s,?_⟩
  rintro ⟨V,i,hv,t⟩
  rw [← StalkRing.restrict Y.R i hv]
  exact annihilates f hv _ t
end ProperImage
end Oka.Grauert.AnalyticSpace
