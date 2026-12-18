module

public import Oka.AnalyticSpaceCohomologyFunctions
public import Oka.AnalyticSpacePasteUnit

/-! An arbitrary base change preserves all actual fibre groups, with proper support and no flatness. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open BaseChange Cohomology
variable (h : ProperSupport f.base M) (sq : IsPullback j g f k)

def transport (q : ℕ) (z : Z) :
    ↥(Cohomology.group f M q (k.base z)) ≃ₗ[ℂ]
      ↥(Cohomology.group g ((pull j).obj M) q z) :=
  (identify f M q (k.base z) h).symm.trans
    ((actual f M q ((FibreProduct.canonical g (pointIn z)).paste_horiz sq) star h).trans
      (coefficientEquiv _ q (pullCompose j (pullback.fst g (pointIn z)) M)))

include h sq

theorem dimension_pull (q : ℕ) (z : Z) :
    dimension g ((pull j).obj M) q z = dimension f M q (k.base z) :=
  (transport h sq q z).symm.finrank_eq

theorem level_pull (q r : ℕ) :
    {z | r ≤ dimension g ((pull j).obj M) q z} =
    k.base ⁻¹' {y | r ≤ dimension f M q y} :=
  Set.ext fun z => by rw [Set.mem_preimage,Set.mem_ofPred_eq,Set.mem_ofPred_eq,dimension_pull h sq]
end Oka.Grauert.AnalyticSpace.TopDegree
