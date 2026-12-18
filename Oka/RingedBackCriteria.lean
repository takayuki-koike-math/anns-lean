module

public import Oka.RingedBackComparison

/-! Monomorphism and epimorphism tests for a sheaf adjoint, before or after passage to all stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Ringed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable (σ : Arrow R S f)
variable (c : ℂ →+* Coeff S ⊤) (d : ℂ →+* Coeff R ⊤) (x : X)
variable {M M' : SheafOfModules.{0} S} {N N' : SheafOfModules.{0} R}
variable (v : M ⟶ push σ N)
variable {A : Functions X} {B : Functions Y}
variable (T : Thickening R A) (D : Thickening S B)
open StalkRing
open scoped TensorProduct

theorem adjoint_injective :
    Function.Injective (morph d x (adjoint σ v)) ↔
      Function.Injective (IdealOver.tensor σ c d x v T D) := by
  let e := stalkEquiv σ c d x M T D
  have l := adjoint_stalk σ c d x v T D
  constructor
  · intro t z w j
    apply e.injective
    apply t
    exact (l z).trans (j.trans (l w).symm)
  · intro t z w j
    obtain ⟨z,rfl⟩ := e.surjective z
    obtain ⟨w,rfl⟩ := e.surjective w
    exact congrArg e (t ((l z).symm.trans (j.trans (l w))))

theorem adjoint_surjective :
    Function.Surjective (morph d x (adjoint σ v)) ↔
      Function.Surjective (IdealOver.tensor σ c d x v T D) := by
  let e := stalkEquiv σ c d x M T D
  have l := adjoint_stalk σ c d x v T D
  constructor
  · intro t z
    obtain ⟨w,rfl⟩ := t z
    obtain ⟨w,rfl⟩ := e.surjective w
    exact ⟨w,(l w).symm⟩
  · intro t z
    obtain ⟨w,rfl⟩ := t z
    exact ⟨e w,l w⟩

theorem adjoint_mono :
    Mono (adjoint σ v) ↔ ∀ x, Function.Injective (IdealOver.tensor σ c d x v T D) := by
  rw [ClosedChange.mono_iff d]
  exact forall_congr' fun x => adjoint_injective σ c d x v T D

theorem adjoint_epi :
    Epi (adjoint σ v) ↔ ∀ x, Function.Surjective (IdealOver.tensor σ c d x v T D) := by
  rw [FormalLifts.stalk_epi d]
  exact forall_congr' fun x => adjoint_surjective σ c d x v T D
end Oka.Grauert.Ringed
