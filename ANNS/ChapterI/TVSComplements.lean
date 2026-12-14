module

public import ANNS.ChapterI.FunctionalAnalysis
public import Mathlib.Topology.Algebra.Module.Complement

/-! # ANNS I.6.5, I.6.7 and Mini-Exercise I.6.8

Topological complements are distinguished from algebraic complements using
mathlib's `Submodule.IsTopCompl`. For I.6.8, the restriction-surjectivity hypothesis
is exactly the one in ANNS, not a new accepted input. The construction follows
the Appendix, p. 822: extend each dual basis vector and sum to obtain a continuous
projection. I.6.7's final Banach-space counterexample cited to [Wh] is not covered.
-/

@[expose] public section

open Module Topology

namespace ANNS.ChapterI

/-- I.6.5, mathematical observation: every complex vector space becomes a compact
TVS with its indiscrete topology. There is no finite-dimension premise. -/
theorem remark_6_5 (V : Type*) [AddCommGroup V] [Module ℂ V] :
    let _ : TopologicalSpace V := ⊤
    IsTopologicalAddGroup V ∧ ContinuousSMul ℂ V ∧ CompactSpace V := by
  let _ : TopologicalSpace V := ⊤
  exact ⟨inferInstance, ⟨continuous_top⟩, inferInstance⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]

omit [ContinuousSMul ℂ V] in
/-- I.6.7: topological direct sums are characterized by continuous projections. -/
theorem remark_6_7_projections (A B : Submodule ℂ V) (h : IsCompl A B) :
    A.IsTopCompl B ↔ Continuous (A.projectionOnto B h) ∧
      Continuous (B.projectionOnto A h.symm) := by
  exact ⟨fun ht ↦ ⟨ht.continuous_projectionOnto, ht.symm.continuous_projectionOnto⟩,
    fun hc ↦ (Submodule.IsCompl.isTopCompl_iff_projectionOnto h).mpr hc.1⟩

omit [ContinuousSMul ℂ V] in
/-- I.6.7: the actual addition equivalence is a homeomorphism exactly for a TVS sum. -/
theorem remark_6_7_homeomorph (A B : Submodule ℂ V) (h : IsCompl A B) :
    A.IsTopCompl B ↔ IsHomeomorph (A.prodEquivOfIsCompl B h) :=
  Submodule.IsCompl.isTopCompl_iff_isHomeomorph_prodEquivOfIsCompl h

omit [ContinuousSMul ℂ V] in
/-- I.6.7: both summands of a Hausdorff TVS direct sum are closed. -/
theorem remark_6_7_closed [T2Space V] {A B : Submodule ℂ V} (h : A.IsTopCompl B) :
    IsClosed (A : Set V) ∧ IsClosed (B : Set V) := ⟨h.isClosed, h.isClosed'⟩

/-- I.6.8, constructive step: extend the dual basis to obtain a continuous projection. -/
theorem mini_6_8_projection [T2Space V] (A : Submodule ℂ V) [FiniteDimensional ℂ A]
    (hsurj : Function.Surjective (fun g : V →L[ℂ] ℂ ↦ g.comp A.subtypeL)) :
    ∃ P : V →L[ℂ] A, ∀ a : A, P (a : V) = a := by
  classical
  let b := finBasis ℂ A
  let α (i : Fin (finrank ℂ A)) : A →L[ℂ] ℂ :=
    ⟨b.coord i, (b.coord i).continuous_of_finiteDimensional⟩
  choose g hg using fun i ↦ hsurj (α i)
  let P : V →L[ℂ] A := ∑ i, (g i).smulRight (b i)
  refine ⟨P, fun a ↦ ?_⟩
  have hext (i : Fin (finrank ℂ A)) : g i (a : V) = b.repr a i := by
    exact congrArg (fun f : A →L[ℂ] ℂ ↦ f a) (hg i)
  change (∑ i, (g i).smulRight (b i)) (a : V) = a
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, hext]
  exact b.sum_repr a

/-- I.6.8: the projection kernel is a closed topological complement. -/
theorem mini_6_8 [T2Space V] (A : Submodule ℂ V) [FiniteDimensional ℂ A]
    (hsurj : Function.Surjective (fun g : V →L[ℂ] ℂ ↦ g.comp A.subtypeL)) :
    ∃ B : Submodule ℂ V, IsClosed (B : Set V) ∧ A.IsTopCompl B := by
  obtain ⟨P, hP⟩ := mini_6_8_projection A hsurj
  exact ⟨P.ker, P.isClosed_ker, ContinuousLinearMap.isTopCompl_of_proj hP⟩

/-- I.6.8, reusable coordinate form: addition identifies `A × B` with the original TVS. -/
theorem mini_6_8_equiv [T2Space V] (A : Submodule ℂ V) [FiniteDimensional ℂ A]
    (hsurj : Function.Surjective (fun g : V →L[ℂ] ℂ ↦ g.comp A.subtypeL)) :
    ∃ B : Submodule ℂ V, IsClosed (B : Set V) ∧
      ∃ e : (A × B) ≃L[ℂ] V, ∀ x, e x = (x.1 : V) + x.2 := by
  obtain ⟨B, hB, htop⟩ := mini_6_8 A hsurj
  exact ⟨B, hB, A.prodEquivOfIsTopCompl B htop, fun _ ↦ rfl⟩

end ANNS.ChapterI
