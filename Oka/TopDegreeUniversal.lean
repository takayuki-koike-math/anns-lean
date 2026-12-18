module

public import Oka.TopDegreePoint

/-! Universal base change in the top degree, without flatness, and the projection formula for every coherent coefficient. -/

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

open BaseChange AnalyticDimension

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem base_change (sq : IsPullback j g f k)
    (b : ∀ z : Z, Bounded X.A (moduleSupport M ∩ Fiber f.base (k.base z)) q) :
    IsIso (change sq q M) := by
  apply cofinal_iso sq q h m
  intro z n
  let _ := thick_subsingleton z n
  refine ⟨n,le_rfl,point_test h m (k.base z) (b z) _ (fun w => ?_)⟩
  exact congrArg k.base ((thick_locus z n).le w.property : w.val = z)

theorem arbitrary (k : Z ⟶ Y)
    (b : ∀ z : Z, Bounded X.A (moduleSupport M ∩ Fiber f.base (k.base z)) q) :
    IsIso (comparison f k q M) :=
  TopDegree.base_change h m (FibreProduct.canonical f k) b

theorem universal (b : Bound f M q) : CommutesUniversally f M q :=
  fun _ k => arbitrary h m k (fun z => b (k.base z))

theorem projection (b : Bound f M q) (n : Coherent Y.R N) :
    IsIso (Projection.arrow f N M q) :=
  (Projection.universal_iso q h m).mp (universal h m b) n

omit h in
theorem proper (p : IsProperMap f.base) (b : ∀ y : Y, Bounded X.A (Fiber f.base y) q) :
    CommutesUniversally f M q :=
  universal (properSupport_of_proper p M) m (fun y => (b y).subset inter_subset_right)
end Oka.Grauert.AnalyticSpace.TopDegree
