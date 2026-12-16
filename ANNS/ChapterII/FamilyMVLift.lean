module

public import ANNS.ChapterII.FamilyMVClass

/-! # ANNS II.3.73–74. Construct a lift and an explicit closed representative on the intersection. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Diagram

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

open CompactMV
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69
variable (D : Diagram E X) {F : SheafOfModules.{0} (Coeff X)} {a : F ⟶ D.K.X 0}
    (k : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)

/-- The lift can be constructed before taking any quotient. -/
theorem split_cycle (h : U ⊔ V = ⊤) (q : ℕ) (c : D.relCycles ⊤ q) :
    ∃ u : D.Term (withinOpen U) q, ∃ v : D.Term (withinOpen V) q, u.val - v.val = c.val.val := by
  obtain ⟨_,_,u,v,_,_,_,_,e⟩ :=
    fine_lifts (Coeff X) (D.w q).term h (D.w q).fine c.val
  exact ⟨u,v,e⟩

theorem common_derivative (q : ℕ) (c : D.relCycles ⊤ q)
    (u : D.Term (withinOpen U) q) (v : D.Term (withinOpen V) q) (e : u.val - v.val = c.val.val) :
    ∃ z : D.relCycles (U ⊓ V) (q+1),
      z.val.val = D.δ q u.val ∧ z.val.val = D.δ q v.val := by
  have ed : D.δ q u.val = D.δ q v.val := by
    rw [← sub_eq_zero,← map_sub,e]
    exact congrArg Subtype.val (show D.δs (withinOpen ⊤) q c.val = 0 from c.property)
  have hu : (D.w (q+1)).support (D.δ q u.val) ∈ (withinOpen U).sets :=
    (D.δs (withinOpen U) q u).property
  have hv : (D.w (q+1)).support (D.δ q u.val) ∈ (withinOpen V).sets := by
    rw [ed]
    exact (D.δs (withinOpen V) q v).property
  let z : D.Term (withinOpen (U ⊓ V)) (q+1) :=
    ⟨D.δ q u.val,hu.1,fun _ hx ↦ ⟨hu.2 hx,hv.2 hx⟩⟩
  exact ⟨⟨z,Subtype.ext (D.sq q u.val)⟩,rfl,ed⟩

end ANNS.ChapterII.LocalDeRham.Diagram
