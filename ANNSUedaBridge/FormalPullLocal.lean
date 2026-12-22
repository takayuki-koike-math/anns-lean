module

public import ANNSUedaBridge.FormalPullEquiv

/-! # ANNS IV.7.4. Local criterion in the quotient sheaf, on the original patch. -/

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
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} 

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (ℂ × ℂ) Y]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y] {D : Set Y}
namespace Infinitesimal
variable {x : C} {y : D} {m n : ℕ}

variable {U : Opens C} {V : Opens D}

theorem of_local (a : ∀ p : U, PointRing (E := ℂ × ℂ) C n p.val)
    (h : ∀ p : U, ∃ (W : Set X) (ho : IsOpen W) (f : X → ℂ)
      (hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f W),
      ∀ᶠ q in 𝓝 p, ∃ hq : (q.val : X) ∈ W,
        Ideal.Quotient.mk _ (Main.scalarPointGerm W ho f hf q.val hq) = a q) :
    (localPredicate (E := ℂ × ℂ) C n).pred a := by
  intro p
  obtain ⟨W,ho,f,hf,he⟩ := h p
  obtain ⟨T,hT,hTo,hp⟩ := mem_nhds_iff.mp he
  let B : Opens C := ⟨Subtype.val '' T,U.isOpen.isOpenMap_subtypeVal _ hTo⟩
  have hi : B ≤ U := by
    rintro _ ⟨q,_,rfl⟩
    exact q.property
  have he' (q : B) : (⟨q.val,hi q.property⟩ : U) ∈ T := by
    obtain ⟨q,⟨r,hr,rfl⟩⟩ := q
    exact hr
  let A : Representative (E := ℂ × ℂ) C B := {
    domain := W
    isOpen := ho
    contains q := (hT (he' q)).choose
    func := f
    holomorphic := hf }
  refine ⟨B,⟨p,hp,rfl⟩,homOfLE hi,A,?_⟩
  funext q
  exact (hT (he' q)).choose_spec

end Infinitesimal
end
end ANNS.ChapterIV.SmoothCurve
