module

public import Oka.GenerationExceptional

/-! Finite supported fibres are characterized by global generation of every coherent module carried by the support, equivalently by the point-ideal tests. -/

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

def All (R : TopCat.Sheaf RingCat.{0} (TopCat.of X)) (Z : Set X) : Prop :=
  ∀ N : SheafOfModules.{0} R, moduleSupport N ⊆ Z → Coherent R N → Epi (Evaluation N)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem empty : All R Z ↔ failure R Z = ∅ := by
  refine ⟨fun h => Set.eq_empty_of_forall_notMem ?_,?_⟩
  · rintro x ⟨N,i,hn,e⟩
    exact e (generated_of_epi (h N i hn) x)
  · intro h N i hn
    apply epi_of_generated
    intro x
    by_contra e
    have hx : x ∈ failure R Z := ⟨N,i,hn,e⟩
    rw [h] at hx
    exact hx.elim

include u a b H hz hf

theorem criterion : All R Z ↔ ∀ p, (Z ∩ Fiber f p).Finite := by
  rw [empty,← Set.image_eq_empty (f := f),image u a b H hz hf]
  constructor
  · intro h p
    exact Classical.byContradiction fun e => (Set.notMem_empty p) (h ▸
      (show p ∈ {y | (Z ∩ Fiber f y).Infinite} from e))
  · exact fun h => Set.eq_empty_of_forall_notMem fun p e => e (h p)

theorem point_criterion : All R Z ↔
    ∀ (y : X) (i : ({y} : Set X) ⊆ Z) (x : X), x ≠ y → Generated (relativeIdeal T i) x := by
  rw [empty,← by_points u a b H hz hf]
  constructor
  · intro h y i x e
    by_contra k
    have hx : x ∈ pointTests T Z := ⟨y,i,e,k⟩
    rw [h] at hx
    exact hx.elim
  · intro h
    exact Set.eq_empty_of_forall_notMem fun x ⟨y,i,e,k⟩ => k (h y i x e)

omit hz hf in
theorem first (hp : ProperSupport f M) (hm : Coherent R M) :
    All R (moduleSupport M) ↔ ∀ N : SheafOfModules.{0} R, moduleSupport N ⊆ moduleSupport M →
      Coherent R N → Subsingleton ((under N).H 1) :=
  (criterion u a b H (support_analytic_thickening T a hm) hp).trans
    (Leray.all_finite_iff u a b H hp hm)
end Oka.Grauert.Generation
