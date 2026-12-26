module

public import ANNSUedaBridge.Ueda81AtPoint
public import ANNSUedaBridge.Ueda81HomProduct

/-! # ANNS IV.8.1. An inverse coefficient is holomorphic after division in each chart. -/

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
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
variable {J K I : Type} {Ω Ψ : Set X} {m n : ℕ}
    {A : System C J Ω} {B : System C K Ψ} {ι : K → J}

namespace System

namespace Graded
variable (A : System C J Ω) {U V : Opens C}

/-- The local conormal frame as a section of the first graded piece. -/
def localBasis (i : J) (h : U ≤ A.W i) : (degree C 0).group U := by
  let f : (p : U) → R p.val 1 := fun p => (basis A p.val i (h p.property)).val
  have e : f = fun p : U => Power.mult A p.val i (h p.property) 0 ((1 : S U 0).val p) := by
    funext p
    change Ideal.Quotient.mk _ (germ A.toCover i p.val (h p.property)) =
      Power.mult A p.val i (h p.property) 0 1
    rw [← map_one (Ideal.Quotient.mk (ideal C p.val.val ^ (0+1))),Power.mult_mk,pow_one,mul_one]
  exact ⟨f,(degree_test _).mpr ⟨e.symm ▸ Power.local_product A i h (1 : S U 0) 0,
    fun p => (basis A p.val i (h p.property)).property⟩⟩

variable (h : interior C = ∅)

include h in
theorem regular_on (F : (homSheaf C n).group V)
    (a : (p : V) → Piece p.val n)
    (he : ∀ p,act (a p) = F.val p)
    (i : J) (uv : U ≤ V) (ui : U ≤ A.W i) :
    (degree C n).pred (U := U) (fun p => (a ⟨p.val,uv p.property⟩).val) := by
  let v := evaluate F uv (localBasis A i ui)
  have hz := (degree_test v.val).mp v.property
  let b : S U (n+1+1) := ⟨v.val,hz.1⟩
  choose f hf using fun p : U => Power.mult_surj A p.val i (ui p.property)
    (v.val p) (hz.2 p)
  let g : S U 0 := ⟨f,Power.local_division A h i ui b f hf⟩
  have ht (p : U) : term A p.val i (ui p.property) n (f p) =
      a ⟨p.val,uv p.property⟩ := by
    apply act_injective A p.val i (ui p.property) h n
    rw [he]
    exact act_of_image A p.val i (ui p.property) _ (f p) (hf p)
  have e : (fun p : U => (a ⟨p.val,uv p.property⟩).val) =
      (fun p : U => Power.mult A p.val i (ui p.property) n (g.val p)) :=
    funext fun p => congrArg Subtype.val (ht p).symm
  rw [e]
  exact (degree_test _).mpr ⟨Power.local_product A i ui g n,fun _ => Power.mult_lower _ _ _ _ _ _⟩

end Graded

end System

end
end ANNS.ChapterIV.SmoothCurve
