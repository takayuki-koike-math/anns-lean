module

public import ANNSUedaBridge.LogarithmicValues

/-! # ANNS IV.6.11. Removing the locally constant value of a global unit. -/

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

/-- Constancy of every global reduced function on the germs of components. -/
def Rigid (C : Set X) := ∀ (s : Space C 0) (p : C),
  ∀ᶠ x in 𝓝[C] p.val,reducedValue s x = reducedValue s p.val

theorem rigid_curve [T2Space X] (hr : ReducedAnalyticCurve C) (hc : IsCompact C) :
    Rigid C := reduced_constant hr hc

theorem constant_unit (f : X → ℂ) (hn : ∀ p : C, f p.val ≠ 0)
    (hl : ∀ p : C, ∀ᶠ x in 𝓝[C] p.val, f x = f p.val) :
    ∃ u : (along C).group ⊤, ∀ p : C,AnalyticGerm.eval p.val
      (u.val ⟨p,trivial⟩).toMul.val = f p.val := by
  let u (p : C) : AnalyticGerm.Star p.val :=
    Additive.ofMul (Line.unitGerm univ isOpen_univ (fun _ => f p.val)
      contMDiffOn_const (fun _ _ => hn p) _ trivial)
  refine ⟨⟨fun q => u q.val,?_⟩,fun _ => rfl⟩
  intro p
  obtain ⟨D,hs,ho,hp⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hl p.val))
  refine ⟨D,ho,hp,fun _ => f p.val.val,contMDiffOn_const,?_⟩
  intro q hq
  have e : f q.val.val = f p.val.val := hs hq q.val.property
  exact congrArg (AnalyticGerm.constant q.val.val) e

theorem global_unit (hr : Rigid C) (u : (jetUnits C 0).group ⊤) :
    ∃ b : (along C).group ⊤, ∀ p : C,AnalyticGerm.eval p.val
      (b.val ⟨p,trivial⟩).toMul.val = pointValue (E := ℂ × ℂ) C 0 p
        (u.val ⟨p,trivial⟩).toMul.val := by
  let s := (toUnit u).val
  have hn (p : C) : reducedValue s p.val ≠ 0 := by
    rw [reduced_at]
    exact ((toUnit u).isUnit.map ((pointValue C 0 p).comp (ev p 0))).ne_zero
  obtain ⟨b,hb⟩ := constant_unit _ hn (hr s)
  exact ⟨b,fun p => (hb p).trans (reduced_at s p)⟩

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
