module

public import Oka.TopDegreeGlobalFinite

/-! A uniform order and dimension formula over a finite collection of top fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 140000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open AnalyticDimension
variable {n d : ℕ} {y : Y} {E : Set Y}
variable (S : IsStein Y.A) (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (b : ∀ y ∈ E, Bounded X.A (moduleSupport M ∩ Fiber f.base y) q)
variable (kE : E.Finite)

include S h m b kE

theorem global_lower (hd : FiniteDimensional ℂ ↥(Cohomology.H X M q)) (r : E → ℕ) :
    let _ := kE.fintype
    ∑ y : E, thickDimension f M q y.val (r y) ≤ Module.finrank ℂ ↥(Cohomology.H X M q) := by
  let _ := kE.fintype
  have (y : E) := thick_finite h m (b y y.property) (r y)
  change ∑ y : E, Module.finrank ℂ ↥(thickGroup f M q y.val (r y)) ≤ _
  rw [← Module.finrank_pi_fintype]
  exact LinearMap.finrank_le_finrank_of_surjective
    (thick_interpolate S h m (finite_isolated kE) b r)

theorem global_equal (hd : FiniteDimensional ℂ ↥(Cohomology.H X M q)) (r : E → ℕ) :
    let _ := kE.fintype
    (∑ y : E, thickDimension f M q y.val (r y)) = Module.finrank ℂ ↥(Cohomology.H X M q) ↔
      Function.Bijective (toThick f M q r) := by
  let _ := kE.fintype
  have (y : E) := thick_finite h m (b y y.property) (r y)
  change (∑ y : E, Module.finrank ℂ ↥(thickGroup f M q y.val (r y))) = _ ↔ _
  rw [← Module.finrank_pi_fintype]
  have t := thick_interpolate S h m (finite_isolated kE) b r
  exact ⟨fun e => ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.symm).mpr t,t⟩,
    fun l => (LinearEquiv.ofBijective _ l).finrank_eq.symm⟩

theorem global_order (i : moduleSupport ((image f q).obj M) ⊆ E)
    (l : Module.finrank ℂ ↥(Cohomology.H X M q) ≤ n+1) :
    Function.Bijective (toThick f M q (fun _ : E => n)) := by
  let _ := kE.fintype
  apply recovery S h m (finite_isolated kE) b _ i
  intro y
  rw [product_rank S h m i (finite_isolated kE) kE] at l
  exact (Finset.single_le_sum (f := fun y : E =>
    Module.finrank ℂ (G Y.scalars ((image f q).obj M) y.val))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)).trans l
end Oka.Grauert.AnalyticSpace.TopDegree
