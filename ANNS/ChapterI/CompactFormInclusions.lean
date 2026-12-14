module

public import ANNS.ChapterI.CompactDeRhamQuotient

/-! # Extension by zero between actual compact-support form spaces

The ambient representative of a test form is already zero outside its open
domain. Inclusion therefore keeps the actual function, and commutation with
exterior differentiation is a theorem, not a complex-map hypothesis.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.CompactFormInclusion
open CompactDeRham ExteriorDerivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U V : Opens E) {p : ℕ}

def inclusion (h : U ≤ V) : Space (F := F) U p →ₗ[ℂ] Space (F := F) V p where
  toFun η := ⟨η,η.contDiff,η.hasCompactSupport,η.tsupport_subset.trans h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem inclusion_apply (h : U ≤ V) (η : Space (F := F) U p) (x : E) :
    inclusion U V h η x=η x := rfl

theorem inclusion_injective (h : U ≤ V) : Injective (inclusion (F := F) (p := p) U V h) := by
  intro η ζ he
  apply TestFunction.ext
  intro x
  exact congrArg (fun a : Space (F := F) V p ↦ a x) he

theorem inclusion_d (h : U ≤ V) (η : Space (F := F) U p) :
    d V p (inclusion U V h η)=inclusion U V h (d U p η) := by
  apply TestFunction.ext
  intro x
  change testD E F p V (inclusion U V h η) x=testD E F p U η x
  rw [testD_apply,testD_apply]
  rfl

def diagonal (p : ℕ) : Space (F := F) (U ⊓ V) p →ₗ[ℂ]
    Space (F := F) U p × Space (F := F) V p :=
  (inclusion (U ⊓ V) U inf_le_left).prod (inclusion (U ⊓ V) V inf_le_right)

def difference (p : ℕ) : (Space (F := F) U p × Space (F := F) V p) →ₗ[ℂ]
    Space (F := F) (U ⊔ V) p :=
  (inclusion U (U ⊔ V) le_sup_left).comp (LinearMap.fst ℂ _ _)-
    (inclusion V (U ⊔ V) le_sup_right).comp (LinearMap.snd ℂ _ _)

theorem diagonal_injective (p : ℕ) : Injective (diagonal (F := F) U V p) := by
  intro η ζ h
  exact inclusion_injective (U ⊓ V) U inf_le_left (congrArg Prod.fst h)

theorem difference_diagonal (p : ℕ) (η : Space (F := F) (U ⊓ V) p) :
    difference U V p (diagonal U V p η)=0 := by
  apply TestFunction.ext
  intro x
  change η x-η x=0
  exact sub_self _

theorem range_diagonal (p : ℕ) : (diagonal (F := F) U V p).range=(difference (F := F) U V p).ker := by
  ext z
  constructor
  · rintro ⟨η,rfl⟩
    exact difference_diagonal U V p η
  · intro hz
    have he : (z.1 : E → _)=(z.2 : E → _) := by
      funext x
      have h := congrArg (fun η : Space (F := F) (U ⊔ V) p ↦ η x) hz
      change z.1 x-z.2 x=0 at h
      exact sub_eq_zero.mp h
    let η : Space (F := F) (U ⊓ V) p :=
      ⟨z.1,z.1.contDiff,z.1.hasCompactSupport,fun x hx ↦
        ⟨z.1.tsupport_subset hx,z.2.tsupport_subset (he ▸ hx)⟩⟩
    refine ⟨η,?_⟩
    apply Prod.ext
    · apply TestFunction.ext
      intro x
      rfl
    · apply TestFunction.ext
      intro x
      exact congrFun he x

end ANNS.CompactFormInclusion
