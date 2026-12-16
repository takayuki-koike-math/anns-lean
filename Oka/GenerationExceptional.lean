module

public import Oka.GenerationTest
public import Oka.GenerationTheoremA

/-! The analytic locus on which Theorem A fails for some coherent sheaf carried by a given proper support. Single-point ideals on the reduction suffice. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Generation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs Remmert SupportedFibres
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {x y : X} {Z K L : Set X} {E : Set Y} {V W : Opens Y} {U P Q : Opens X}
variable {I : Type} [Fintype I]
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hz : AnalyticSubset A Z) (hf : IsProperMap (fun x : Z => f x.val))

def failure (R : TopCat.Sheaf RingCat.{0} (TopCat.of X)) (Z : Set X) :=
  {x | ∃ N : SheafOfModules.{0} R, moduleSupport N ⊆ Z ∧ Coherent R N ∧ ¬Generated N x}

def pointTests (T : Thickening R A) (Z : Set X) :=
  {x | ∃ (y : X) (i : ({y} : Set X) ⊆ Z), x ≠ y ∧ ¬Generated (relativeIdeal T i) x}

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem monotone {L : Set X} (i : L ⊆ Z) : exceptional f L ⊆ exceptional f Z :=
  fun _ h => closure_mono (sdiff_subset_sdiff (inter_subset_inter_left _ i) Subset.rfl) h

include a hz in
theorem tests_le : pointTests T Z ⊆ failure R Z := by
  rintro x ⟨y,i,_,e⟩
  exact ⟨_,relative_support T i hz.closed,relative_coherent T a i hz (finite_singleton y),e⟩

include a b hz hf

theorem exceptional_le (g : Map A B f) (T : Thickening R A) :
    exceptional f Z ⊆ pointTests T Z := by
  intro x hx
  obtain ⟨y,⟨⟨⟨⟨hxz,hyz⟩,_⟩,e⟩,h⟩⟩ := occurs_off a b g hz hf hx
  exact ⟨y,singleton_subset_iff.mpr hyz,h,
    fails T _ (singleton_subset_iff.mpr hxz) isClosed_singleton h (mem_singleton y) e⟩

include u H

theorem failure_le : failure R Z ⊆ exceptional f Z := by
  rintro x ⟨N,i,hn,he⟩
  have p : ProperSupport f N := (support_proper (f := f) A hz.closed hf).mono (by
    rwa [quotient_support,hz.closed.closure_eq])
  exact Classical.byContradiction fun h => he
    (off_exceptional u a b H p hn (fun k => h (monotone i k)))

theorem locus : failure R Z = exceptional f Z :=
  Subset.antisymm (failure_le u a b H hz hf)
    ((exceptional_le a b hz hf g T).trans (tests_le a hz))

theorem by_points : pointTests T Z = failure R Z :=
  Subset.antisymm (tests_le a hz)
    ((failure_le u a b H hz hf).trans (exceptional_le a b hz hf g T))

theorem analytic : AnalyticSubset A (failure R Z) := by
  rw [locus u a b H hz hf]
  exact analytic_exceptional a b g hz hf

theorem image :
    f '' failure R Z = {p | (Z ∩ Fiber f p).Infinite} := by
  rw [locus u a b H hz hf,exceptional_eq a b g hz hf,Set.image_image]
  exact image_residual a b g hz hf
end Oka.Grauert.Generation
