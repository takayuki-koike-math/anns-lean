module

public import Oka.FormalComparisonRees
public import Oka.FormalComparisonNatural
public import Oka.ExceptionalOrder

/-! The same Artin–Rees bound works for the maps on all higher direct image stalks at a given point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic FormalLifts
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hk : ProperSupport f N) (hN : Coherent R N)

variable (J : Ideal (stalk S p))

def Corrects (j : ℕ) : Prop :=
  ∀ n : ℕ, ∀ v : E u q c p M, InPower c p J (Parameter.image u N q) (j+n) (pushMap u q c p w v) →
    ∃ x, pushMap u q c p w x = 0 ∧ InPower c p J (Parameter.image u M q) n (v-x)

include a b hk hN

theorem common_correction :
    ∃ k : ℕ, ∀ j ≥ k, ∀ q, Corrects u w q c p J j := by
  obtain ⟨V,m,hp,hm⟩ := grauert_support_vanishing u a b hk p
  obtain ⟨k,e⟩ := Exceptional.uniform (I := Fin m) (P := fun i j => Corrects u w i.val c p J j)
    (fun i => germ_correction D c p J (derivedMap u w i.val) b
      (grauert_on_support u a b hk hN i.val).1)
  refine ⟨k,fun j hj q => ?_⟩
  by_cases h : q < m
  · exact e j hj ⟨q,h⟩
  have ht : p ∉ moduleSupport (Parameter.image u N q) :=
    fun t => t ⟨V,hp,hm Subset.rfl hN q (le_of_not_gt h)⟩
  intro n x _
  exact ⟨x,germ_zero c ht _,by rw [sub_self]; exact Submodule.zero_mem _⟩
end Oka.Grauert.FormalComparison
