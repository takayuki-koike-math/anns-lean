module

public import ANNS.ChapterIII.HolomorphicMontel
public import ANNS.ChapterIII.CompactBounds

/-! # ANNS III.1, pp.363–365. One subsequence for the functions and every partial -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 910000
set_option synthInstance.maxHeartbeats 85000

namespace ANNS.ChapterIII.Holomorphic

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Set Filter
open scoped Topology ContDiff

variable {n : ℕ} {V : Opens (H n)}

attribute [local instance] loc

open Bornology Polydisc

theorem bounded_iff {B : Set (AlgebraOn V)} : IsVonNBounded ℂ B ↔
    ∀ T : Set V, IsCompact T → ∃ M : ℝ, ∀ f ∈ B, ∀ x ∈ T, ‖f.val x‖ ≤ M := by
  have h := CompactOpen.vonN_iff (compactAlgebra V).toSubmodule (CompactExhaustion.choice V)
    (B := B)
  exact h

theorem frechet (V : Opens (H n)) : CompleteSpace (AlgebraOn V) ∧
    MetrizableSpace (AlgebraOn V) ∧ LocallyConvexSpace ℝ (AlgebraOn V) := by
  have h := CompactOpen.compact_seminorms (compactAlgebra V).toSubmodule
    (CompactExhaustion.choice V)
  exact ⟨compactAlgebra_complete V,compactAlgebra_metrizable V,h.toLocallyConvexSpace⟩

def ofDifferentiable (V : Opens (H n)) (f : H n → ℂ) (h : DifferentiableOn ℂ f V) :
    AlgebraOn V :=
  ⟨⟨fun x ↦ f x.val,h.continuousOn.comp_continuous continuous_subtypeVal
    (fun x ↦ x.property)⟩, (mem_iff V _).mpr ⟨f,h,fun _ ↦ rfl⟩⟩

theorem montel_sequence {D : Set (H n)} (hD : IsOpen D) {u : ℕ → H n → ℂ}
    (hf : ∀ j, DifferentiableOn ℂ (u j) D)
    (hb : ∀ S, S ⊆ D → IsCompact S → ∃ M : ℝ, ∀ j, ∀ x ∈ S, ‖u j x‖ ≤ M) :
    ∃ (g : H n → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ AnalyticOnNhd ℂ g D ∧
      TendstoLocallyUniformlyOn (u ∘ φ) g atTop D ∧
      ∀ a, TendstoLocallyUniformlyOn (fun j ↦ multiD a (u (φ j))) (multiD a g) atTop D := by
  let V : Opens (H n) := ⟨D,hD⟩
  let F (j : ℕ) := ofDifferentiable V (u j) (hf j)
  have H : IsVonNBounded ℂ (range F) := by
    apply bounded_iff.mpr
    intro T hT
    obtain ⟨M,hM⟩ := hb (Subtype.val '' T) (by rintro _ ⟨x,_,rfl⟩;exact x.property)
      (hT.image continuous_subtypeVal)
    refine ⟨M,?_⟩
    rintro _ ⟨j,rfl⟩ x hx
    exact hM j x.val ⟨x,hx,rfl⟩
  obtain ⟨g,φ,hφ,hl⟩ := subsequence H
  have hlim : TendstoLocallyUniformlyOn (u ∘ φ) (fill V g.val) atTop D := by
    apply (tendsto_iff.mp hl).congr
    intro j
    exact fill_eq (V := V) (g := (F (φ j)).val) (f := u (φ j)) (fun _ ↦ rfl)
  exact ⟨_,φ,hφ,analytic_fill g,hlim,(weierstrass hD (fun j ↦ hf (φ j)) hlim).2⟩

end ANNS.ChapterIII.Holomorphic
