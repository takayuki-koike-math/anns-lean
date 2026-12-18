module

public import Oka.TopDegreeVariation
public import Oka.FibreDimensionJumpBound

/-! Absolute cohomology of a fibre vanishes above its support dimension. Positive level sets satisfy a dimension bound. -/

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

open AnalyticDimension FibreDimension
variable {y : Y} {d n : ℕ}

theorem jumpOn_mono (f : X ⟶ Y) (E : Set X) (l : d ≤ q) :
    jumpOn f E q ⊆ jumpOn f E d :=
  Set.image_mono fun _ ⟨u,v⟩ => ⟨u,le_trans (Nat.cast_le.mpr l) v⟩

variable (h : ProperSupport f.base M) (m : Coherent X.R M)
include h m

theorem zero_off_jump (e : y ∉ jumpOn f (moduleSupport M) q) :
    Cohomology.dimension f M q y = 0 := by
  have b := (not_jumpOn f (support_analytic_thickening X.T X.atlas m) y q).mp
    (fun a => e (jumpOn_mono f _ (Nat.le_succ q) a))
  exact (zero_iff h m b).mpr (fun a => e (support_bound h m q a))

theorem above (b : Bounded X.A (moduleSupport M ∩ Fiber f.base y) d)
    (l : d < q) : Subsingleton ↥(Cohomology.group f M q y) := by
  have s := (not_jumpOn f (support_analytic_thickening X.T X.atlas m) y d).mpr b
  let := Cohomology.fibre_finite f M q y h m
  exact (Module.finrank_zero_iff (R := ℂ)).mp
    (zero_off_jump h m (fun a => s (jumpOn_mono f _ l a)))

theorem all_near (b : Bounded X.A (moduleSupport M ∩ Fiber f.base y) d) :
    ∀ᶠ z in 𝓝 y, ∀ i, d < i → Subsingleton ↥(Cohomology.group f M i z) := by
  filter_upwards [near_bound h m b] with z bz i l
  exact above h m bz l

theorem level_subset {r : ℕ} (s : 0 < r) :
    {y | r ≤ Cohomology.dimension f M q y} ⊆ jumpOn f (moduleSupport M) q := by
  intro y v
  by_contra e
  exact (ne_of_gt (s.trans_le v)) (zero_off_jump h m e)

theorem level_bound {r : ℕ} (s : 0 < r) (t : Bounded X.A (moduleSupport M) (n+q)) :
    Bounded Y.A {y | r ≤ Cohomology.dimension f M q y} n :=
  (jumpOn_bound (support_analytic_thickening X.T X.atlas m) h t).subset (level_subset h m s)
end Oka.Grauert.AnalyticSpace.TopDegree
