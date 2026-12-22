module

public import ANNSUedaBridge.KernelInjective

/-! # ANNS IV.6.11. Restricting exponentiation to the specified subgroups. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient
set_option maxHeartbeats 180000
set_option Elab.async false
namespace Logarithmic
variable {m n : ℕ} {U : Opens C} {a : ∀ p : U, Stalk p.val.val} {I : Type} {T : I → Opens C}

variable {p : C}

open AnalyticPicard

open Line.GlobalJet

variable {M G : Type*} [AddCommGroup M] [Group G]

def onSubgroup (K : AddSubgroup M) (H : Subgroup G)
    (f : Multiplicative M →* G)
    (hh : ∀ y : G,y ∈ H ↔ ∃ x : M,x ∈ K ∧ f (Multiplicative.ofAdd x) = y) :
    Multiplicative K →* H where
  toFun a := ⟨f (Multiplicative.ofAdd a.toAdd.val),
    (hh _).mpr ⟨_,a.toAdd.property,rfl⟩⟩
  map_one' := Subtype.ext f.map_one
  map_mul' _ _ := Subtype.ext (f.map_mul _ _)

def subgroupIso (K : AddSubgroup M) (H : Subgroup G)
    (f : Multiplicative M →* G)
    (hh : ∀ y : G,y ∈ H ↔ ∃ x : M,x ∈ K ∧ f (Multiplicative.ofAdd x) = y)
    (hi : ∀ x : M,x ∈ K → f (Multiplicative.ofAdd x) = 1 → x = 0) :
    Multiplicative K ≃* H := by
  refine MulEquiv.ofBijective (onSubgroup K H f hh) ⟨?_,?_⟩
  · intro a b e
    have he : f (Multiplicative.ofAdd a.toAdd.val) = f (Multiplicative.ofAdd b.toAdd.val) :=
      congrArg Subtype.val e
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hi _ (K.sub_mem a.toAdd.property b.toAdd.property)
    exact (map_div f (Multiplicative.ofAdd a.toAdd.val) (Multiplicative.ofAdd b.toAdd.val)).trans
      (div_eq_one.mpr he)
  · intro y
    obtain ⟨x,hx,e⟩ := (hh _).mp y.property
    exact ⟨Multiplicative.ofAdd ⟨x,hx⟩,Subtype.ext e⟩

theorem subgroupIso_apply (K : AddSubgroup M) (H : Subgroup G)
    (f : Multiplicative M →* G) (hh hi) (x : Multiplicative K) :
    (subgroupIso K H f hh hi x).val = f (Multiplicative.ofAdd x.toAdd.val) := rfl

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
