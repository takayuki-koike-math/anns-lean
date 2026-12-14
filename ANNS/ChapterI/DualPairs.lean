module

public import ANNS.ChapterI.LocallyConvex
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-! # ANNS I.6.29–32: dual pairs and weak topologies

The pairing is genuinely bilinear. Separating means injectivity in both
variables; no topology is required to define it. Weak topologies use mathlib's
distinct type synonyms, so the original and weak topologies are never conflated.
Mini-Exercise I.6.30 follows Appendix p. 830: a functional on the line through
a nonzero vector is continuous by finite dimensionality and extends by I.6.26.
-/

@[expose] public section

noncomputable section

open Set Function Topology

namespace ANNS.DualPair

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- The bilinear pairing of Definition I.6.29. -/
abbrev Pairing (E F : Type*) [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] :=
  E →ₗ[ℂ] F →ₗ[ℂ] ℂ

/-- Both maps to the algebraic duals must be injective. -/
def Separating (B : Pairing E F) : Prop := Injective B ∧ Injective B.flip

/-- The zero-annihilator form of separation, used in the Appendix. -/
theorem separating_iff (B : Pairing E F) : Separating B ↔
    (∀ x, (∀ y, B x y = 0) → x = 0) ∧
    (∀ y, (∀ x, B x y = 0) → y = 0) := by
  simp only [Separating, injective_iff_map_eq_zero, LinearMap.ext_iff,
    LinearMap.zero_apply, LinearMap.flip_apply]

/-- The underlying vector space with the weak topology induced by the given pairing. -/
abbrev Weak (B : Pairing E F) := WeakBilin B

/-- The defining seminorms are exactly x ↦ |B(x,y)|. -/
theorem weak_withSeminorms (B : Pairing E F) :
    WithSeminorms (LinearMap.toSeminormFamily B : F → Seminorm ℂ (WeakBilin B)) :=
  B.weakBilin_withSeminorms

/-- The universal property expresses that this is the weakest such topology. -/
theorem continuous_weak_iff (B : Pairing E F) {X : Type*} [TopologicalSpace X]
    (f : X → Weak B) : Continuous f ↔ ∀ y, Continuous (fun x ↦ B (f x) y) :=
  ⟨fun h y ↦ (WeakBilin.eval_continuous B y).comp h,
    WeakBilin.continuous_of_continuous_eval B⟩

/-- Separation in the first variable is already enough for Hausdorffness. -/
theorem weak_t2Space (B : Pairing E F) (hB : Injective B) : T2Space (Weak B) :=
  (WeakBilin.isEmbedding hB).t2Space

section Topological

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- Evaluation pairing V × V-dual → C. -/
abbrev evaluation : Pairing V (StrongDual ℂ V) := (topDualPairing ℂ V).flip

/-- The opposite pairing V-dual × V → C. -/
abbrev dualEvaluation : Pairing (StrongDual ℂ V) V := topDualPairing ℂ V

/-- Appendix I.6.30: a functional separating a nonzero vector, normalized to one. -/
theorem exists_dual_eq_one [PolynormableSpace ℂ V] [T2Space V] {x : V} (hx : x ≠ 0) :
    ∃ f : StrongDual ℂ V, f x = 1 := by
  let : IsTopologicalAddGroup V := PolynormableSpace.isTopologicalAddGroup ℂ V
  let W : Submodule ℂ V := Submodule.span ℂ {x}
  let xW : W := ⟨x, Submodule.mem_span_singleton_self x⟩
  have hxW : xW ≠ 0 := fun h ↦ hx (congrArg Subtype.val h)
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ hxW
  let l : W →L[ℂ] ℂ := ⟨ℓ, ℓ.continuous_of_finiteDimensional⟩
  obtain ⟨f, hf⟩ := StrongDual.exists_extension W l
  exact ⟨f, (hf xW).trans hℓ⟩

/-- Hahn–Banach separates the first variable; extensionality separates the second. -/
theorem evaluation_separating [PolynormableSpace ℂ V] [T2Space V] :
    Separating (evaluation (V := V)) := by
  rw [separating_iff]
  constructor
  · intro x hx
    by_contra h
    obtain ⟨f, hf⟩ := exists_dual_eq_one h
    exact one_ne_zero (hf.symm.trans (hx f))
  · intro f hf
    exact ContinuousLinearMap.ext hf

end Topological

end ANNS.DualPair

namespace ANNS.ChapterI

/-- I.6.29: a dual pair is a bilinear pairing, with separation specified separately. -/
abbrev definition_6_29 (E F : Type*) [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] := DualPair.Pairing E F

/-- I.6.30: Hausdorff locally convex spaces have a separating continuous dual pair. -/
theorem mini_6_30 {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [PolynormableSpace ℂ V] [T2Space V] :
    DualPair.Separating (DualPair.evaluation (V := V)) := DualPair.evaluation_separating

/-- I.6.31: the weak topology of the evaluation pair is exactly the weak-star topology.
The identity linear equivalence is a homeomorphism; the result also holds beyond normed spaces. -/
def mini_6_31 (V : Type*) [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] :
    DualPair.Weak (DualPair.dualEvaluation (V := V)) ≃L[ℂ] WeakDual ℂ V :=
  ContinuousLinearEquiv.refl ℂ _

/-- I.6.32: a separating dual pair has Hausdorff weak topologies. -/
theorem mini_6_32 {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (B : DualPair.Pairing E F) (h : DualPair.Separating B) :
    T2Space (DualPair.Weak B) ∧ T2Space (DualPair.Weak B.flip) :=
  ⟨DualPair.weak_t2Space B h.1, DualPair.weak_t2Space B.flip h.2⟩

end ANNS.ChapterI
