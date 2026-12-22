module

public import ANNSUedaBridge.KernelClosure

/-! # ANNS IV.6.13. One nontrivial line bundle trivial at all orders. -/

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

variable [T2Space X] (hc : IsCompact C)

open scoped Line.GlobalJet
variable (hf : ∀ n,FiniteDimensional ℂ (Space C n))
include hc hf

theorem formal_witness (x : (convergent C).HOne) (hx : x ∈ Kfor C) (hne : x ≠ 0) :
    Exp hc (Multiplicative.ofAdd x) ≠ 1 ∧ rho C (Exp hc (Multiplicative.ofAdd x)) = 1 :=
  ⟨fun e => hne (exp_injective_formal hc (rigid_of_finite (hf 0)) x hx e),
    (exp_formal hc hf _).mpr ⟨x,hx,rfl⟩⟩

variable [TopologicalSpace (convergent C).HOne] [IsTopologicalAddGroup (convergent C).HOne]
    (h : ∀ n,IsClosed ((restriction C n).ker : Set (convergent C).HOne))
    (hn : ¬ T2Space (convergent C).HOne)
include h hn

theorem nonhausdorff_line : ∃ L : Picard C,L ≠ 1 ∧ rho C L = 1 := by
  obtain ⟨x,hx,hne⟩ := nonzero_formal h hn
  exact ⟨_,formal_witness hc hf x hx hne⟩

theorem nonhausdorff_atlas :
    ∃ A : Atlas C,¬ A.line.TrivialNear C ∧ A.line.formalClass A.covers = 1 ∧
      ∀ n,A.line.JetTrivial C n := by
  obtain ⟨L,h1,h2⟩ := nonhausdorff_line hc hf h hn
  obtain ⟨A,rfl⟩ := Quotient.exists_rep L
  refine ⟨A,fun e => h1 (A.class_eq_one.mpr e),h2,?_⟩
  exact (Line.trivial_of_finite A.covers hf).mpr h2

theorem nonhausdorff_failure : ¬ Line.FPLB C := by
  obtain ⟨L,h1,h2⟩ := nonhausdorff_line hc hf h hn
  exact fun hF => h1 (AnalyticPicard.fplb_iff.mp hF (h2.trans (map_one (rho C)).symm))

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
