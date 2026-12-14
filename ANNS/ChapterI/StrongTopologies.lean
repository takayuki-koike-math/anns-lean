module

public import ANNS.ChapterI.MackeyBoundedness

/-! # ANNS I.6.37: the strong topology of a dual pair

The indexing sets really are nonempty bounded sets for the opposite weak
topology. Pointwise boundedness makes their supremum an actual finite
seminorm. The type alias keeps this topology separate from any original one.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function Topology

namespace ANNS.DualPair

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- Boundedness for the opposite weak topology, not for an unspecified topology on F. -/
def WeaklyBounded (B : Pairing E F) (A : Set F) : Prop :=
  TVS.Bounded (show Set (WeakBilin B.flip) from A)

/-- The pointwise form of weak boundedness, by I.6.36. -/
theorem weaklyBounded_iff (B : Pairing E F) (A : Set F) :
    WeaklyBounded B A ↔ ∀ x, BddAbove ((fun y ↦ ‖B x y‖) '' A) := by
  rw [WeaklyBounded, TVS.bounded_iff_seminorm_bddAbove B.flip.weakBilin_withSeminorms]
  rfl

/-- Nonempty weakly bounded sets, indexing the strong seminorms. -/
def BoundedSet (B : Pairing E F) := {A : Set F // A.Nonempty ∧ WeaklyBounded B A}

/-- Pointwise boundedness also bounds the family in the lattice of seminorms. -/
theorem bddAbove_pairing_seminorms (B : Pairing E F) (A : BoundedSet B) :
    BddAbove (range (fun y : A.val ↦ B.toSeminormFamily y.val)) := by
  rw [Seminorm.bddAbove_range_iff]
  intro x
  apply ((weaklyBounded_iff B A.val).mp A.property.2 x).mono
  rintro _ ⟨y, rfl⟩
  exact ⟨y.val, y.property, rfl⟩

/-- The finite supremum seminorm p_A(x) = sup(y in A) |B(x,y)|. -/
def strongSeminorm (B : Pairing E F) (A : BoundedSet B) : Seminorm ℂ E :=
  ⨆ y : A.val, B.toSeminormFamily y.val

theorem strongSeminorm_apply (B : Pairing E F) (A : BoundedSet B) (x : E) :
    strongSeminorm B A x = ⨆ y : A.val, ‖B x y.val‖ :=
  Seminorm.iSup_apply (bddAbove_pairing_seminorms B A) (x := x)

/-- Every member of the bounded set is dominated by its strong seminorm. -/
theorem pairing_le_strongSeminorm (B : Pairing E F) (A : BoundedSet B)
    {y : F} (hy : y ∈ A.val) (x : E) : ‖B x y‖ ≤ strongSeminorm B A x :=
  (le_ciSup (bddAbove_pairing_seminorms B A) ⟨y, hy⟩) x

theorem strongSeminorm_le (B : Pairing E F) (A : BoundedSet B) (p : Seminorm ℂ E)
    (h : ∀ y ∈ A.val, B.toSeminormFamily y ≤ p) : strongSeminorm B A ≤ p := by
  let : Nonempty A.val := A.property.1.to_subtype
  exact ciSup_le fun y ↦ h y.val y.property

/-- Singletons are weakly bounded and supply the weak seminorms. -/
def singletonSet (B : Pairing E F) (y : F) : BoundedSet B :=
  ⟨{y}, singleton_nonempty y, (weaklyBounded_iff B {y}).mpr (by simp)⟩

@[simp] theorem strongSeminorm_singleton (B : Pairing E F) (y : F) :
    strongSeminorm B (singletonSet B y) = B.toSeminormFamily y := by
  apply le_antisymm
  · apply strongSeminorm_le B _ _
    intro z hz
    have hz' : z = y := hz
    subst z
    exact le_rfl
  · intro x
    exact pairing_le_strongSeminorm B (singletonSet B y) (mem_singleton y) x

/-- The vector space E endowed with the strong topology β(E,F). -/
@[nolint unusedArguments]
def Strong (_B : Pairing E F) := E

instance (B : Pairing E F) : AddCommGroup (Strong B) := inferInstanceAs (AddCommGroup E)
instance (B : Pairing E F) : Module ℂ (Strong B) := inferInstanceAs (Module ℂ E)
instance (B : Pairing E F) : TopologicalSpace (Strong B) :=
  (SeminormFamily.moduleFilterBasis (strongSeminorm B)).topology

/-- Forget just the strong topology; retain the underlying vector. -/
def strongLinearEquiv (B : Pairing E F) : Strong B ≃ₗ[ℂ] E := LinearEquiv.refl ℂ E

@[simp] theorem strongLinearEquiv_apply (B : Pairing E F) (x : Strong B) :
    strongLinearEquiv B x = x := rfl

theorem strong_withSeminorms (B : Pairing E F) :
    WithSeminorms (show BoundedSet B → Seminorm ℂ (Strong B) from strongSeminorm B) := ⟨rfl⟩

instance (B : Pairing E F) : IsTopologicalAddGroup (Strong B) :=
  (strong_withSeminorms B).isTopologicalAddGroup

instance (B : Pairing E F) : ContinuousSMul ℂ (Strong B) :=
  (strong_withSeminorms B).continuousSMul

instance (B : Pairing E F) : PolynormableSpace ℂ (Strong B) :=
  (strong_withSeminorms B).toPolynormableSpace

/-- The strong topology is finer than the weak topology. -/
def strongToWeak (B : Pairing E F) : Strong B →L[ℂ] WeakBilin B where
  toLinearMap := LinearMap.id
  cont := B.weakBilin_withSeminorms.continuous_of_continuous_comp (E := Strong B) LinearMap.id (by
    intro y
    simpa only [Seminorm.comp_id, strongSeminorm_singleton] using
      (strong_withSeminorms B).continuous_seminorm (singletonSet B y))

@[simp] theorem strongToWeak_apply (B : Pairing E F) (x : Strong B) : strongToWeak B x = x := rfl

theorem strong_t2Space (B : Pairing E F) (hB : Injective B) : T2Space (Strong B) := by
  let : T2Space (WeakBilin B) := weak_t2Space B hB
  exact T2Space.of_injective_continuous (f := strongToWeak B)
    (fun _ _ h ↦ h) (strongToWeak B).continuous

end ANNS.DualPair

namespace ANNS.ChapterI

/-- I.6.37: strong topology, with the exact weakly bounded-set indexing family. -/
abbrev definition_6_37 {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (B : DualPair.Pairing E F) := DualPair.Strong B

end ANNS.ChapterI
