module

public import Oka.TopDegreeThickInterpolation
public import Oka.DiscreteAnalytic

/-! Kernel of simultaneous restriction to thick fibres and an interpolation witness off a discrete set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 52000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open AnalyticDimension
variable {n d : ℕ} {y : Y} {E : Set Y}
variable (S : IsStein Y.A) (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (t : Remmert.Isolated E)
variable (b : ∀ y ∈ E, Bounded X.A (moduleSupport M ∩ Fiber f.base y) q)

theorem value_thick (r : E → ℕ) (x : ↥(Cohomology.H X M q)) (p : E) :
    toThick f M q r x p = thickBeta f M q p.val (r p) (toStalk f M q p.val x) := by
  rw [toThick,LinearMap.pi_apply,LinearMap.comp_apply]

theorem kernel_thick (r : E → ℕ) (x : ↥(Cohomology.H X M q)) :
    toThick f M q r x = 0 ↔ ∀ p : E,
      toStalk f M q p.val x ∈ (thickBeta f M q p.val (r p)).ker := by
  rw [funext_iff]
  exact forall_congr' fun p => by rw [value_thick,LinearMap.mem_ker,Pi.zero_apply]

include h m b in
theorem thick_zero (r : E → ℕ) (x : ↥(Cohomology.H X M q)) :
    toThick f M q r x = 0 ↔ ∀ p : E,
      toStalk f M q p.val x ∈ LocalRank.powers Y.T Y.scalars ((image f q).obj M) p.val (r p+1) :=
  (kernel_thick r x).trans (forall_congr' fun p => by rw [thick_kernel h m (b p p.property)])

include t in
theorem insert_isolated (y : Y) : Remmert.Isolated (insert y E) := by
  intro p
  filter_upwards [t p,finite_isolated (Set.finite_singleton y) p] with z h k
  rintro (a|a)
  · exact k a
  · exact h a

include S h m t b

theorem outside (r : E → ℕ) (hy : y ∉ E) (v : G Y.scalars ((image f q).obj M) y) :
    ∃ x : ↥(Cohomology.H X M q), toThick f M q r x = 0 ∧
      LocalRank.project Y.T Y.scalars ((image f q).obj M) y (toStalk f M q y x) =
        LocalRank.project Y.T Y.scalars ((image f q).obj M) y v := by
  let p : (insert y E : Set Y) := ⟨y,mem_insert _ _⟩
  let w : ∀ z : (insert y E : Set Y), G Y.scalars ((image f q).obj M) z.val := Pi.single p v
  let d (z : (insert y E : Set Y)) : ℕ := if hz : z.val ∈ E then r ⟨z.val,hz⟩+1 else 1
  obtain ⟨x,l⟩ := stalk_jets S h m (insert_isolated t y) d w
  refine ⟨x,(thick_zero h m b r x).mpr ?_,?_⟩
  · intro z
    let a : (insert y E : Set Y) := ⟨z.val,Set.mem_insert_of_mem _ z.property⟩
    have e : a ≠ p := fun e => hy ((show z.val = y from congrArg Subtype.val e) ▸ z.property)
    have u := l a
    rw [show d a = r z + 1 from dite_eq_left z.property,
      show w a = 0 by simp only [w,Pi.single_eq_of_ne e],sub_zero] at u
    exact u
  · have u := l p
    rw [show d p = 1 from dite_eq_right hy,show w p = v by simp only [w,Pi.single_eq_same]] at u
    rw [← sub_eq_zero,← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr u
end Oka.Grauert.AnalyticSpace.TopDegree
