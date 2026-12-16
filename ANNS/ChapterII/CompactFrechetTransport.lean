module

public import ANNS.ChapterII.CompactFrechetScalar
public import ANNS.ChapterI.LinearInducedTopology

/-! # II.3.118. Transporting the locally convex final topology to sheaf cohomology

The target type keeps the presentation as a parameter. This allows different
choices of sequence to coexist without conflicting topology instances.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {n : ℕ}
open ANNS.NonnegativeCohomology


namespace Sequence

variable {Z : Set X} {F : AbSheaf X} [SectionSpaces F]
    (P : ℕ → Along.Stage Z F) (h : ∀ m, Along.Smaller (P (m+1)) (P m)) (n : ℕ)
variable [Trace.PointSeparated Z] (hZ : IsCompact Z) (hc : Along.CoverCofinal P)

abbrev Center :=
  letI := centerModule P h n hZ hc
  LinearInducedTopology.Model (centerLinear P h n hZ hc).symm

def centerHomeo : Limit P h n ≃L[ℂ] Center P h n hZ hc := by
  let := centerModule P h n hZ hc
  exact (LinearInducedTopology.equiv (centerLinear P h n hZ hc).symm).symm

theorem centerHomeo_apply (x : Limit P h n) :
    (centerHomeo P h n hZ hc x : Hs (Trace.inv Z F) n) = toCenter P h n x := rfl

instance : PolynormableSpace ℂ (Center P h n hZ hc) :=
  ((centerHomeo P h n hZ hc).symm.toHomeomorph.isInducing.withSeminorms
    (f := (centerHomeo P h n hZ hc).symm.toLinearEquiv.toLinearMap)
    (defines P h n)).toPolynormableSpace

def centerIn (i : ℕ) : term P n i →L[ℂ] Center P h n hZ hc :=
  (centerHomeo P h n hZ hc).toContinuousLinearMap.comp ⟨leg P h n i,continuous_leg P h n i⟩

theorem centerIn_apply (i : ℕ) (x : term P n i) :
    (centerIn P h n hZ hc i x : Hs (Trace.inv Z F) n) = centerLeg P n i x :=
  toCenter_leg P h n i x

theorem center_final {B : Type*} [AddCommGroup B] [Module ℂ B] [TopologicalSpace B]
    [PolynormableSpace ℂ B] (f : Center P h n hZ hc →ₗ[ℂ] B) :
    Continuous f ↔ ∀ i, Continuous (f.comp (centerIn P h n hZ hc i).toLinearMap) := by
  refine ⟨fun hf i ↦ hf.comp (centerIn P h n hZ hc i).continuous,fun hf ↦ ?_⟩
  let e := centerHomeo P h n hZ hc
  have he := (final_topology P h n (f.comp e.toLinearEquiv.toLinearMap)).mpr hf
  exact (he.comp e.symm.continuous).congr (fun x ↦ congrArg f (e.apply_symm_apply x))

def center_strict_LF (hf : ∀ m, FrechetIntersections F (P m).family)
    (ht : ∀ m, T2Space (term P n m)) (hs : Strict P h n) :
    StrictPresentation (Center P h n hZ hc) where
  stage := term P n
  groups := fun _ ↦ inferInstance
  modules := fun _ ↦ inferInstance
  structures := fun i ↦ ANNS.Frechet.quotientUniformity (Bc F (P i).family n)
  frechet := term_frechet P n hf ht
  step := step P h n
  strict := hs
  embed := fun i ↦ (centerIn P h n hZ hc i).toLinearMap
  injective := fun i ↦ (centerHomeo P h n hZ hc).injective.comp (leg_injective P h n hs i)
  compatible := fun i x ↦ congrArg (centerHomeo P h n hZ hc) (leg_step P h n i x)
  exhausts := by
    intro x
    obtain ⟨z,rfl⟩ := (centerHomeo P h n hZ hc).surjective x
    obtain ⟨i,a,rfl⟩ := exists_rep P h n z
    exact ⟨i,a,rfl⟩
  continuous := fun i ↦ (centerIn P h n hZ hc i).continuous
  final := center_final P h n hZ hc

end Sequence

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech
