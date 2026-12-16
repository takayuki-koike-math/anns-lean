module

public import ANNS.ChapterII.FamilyMVBoundary
public import ANNS.ChapterII.FamilyMVLift
public import ANNS.ChapterII.FamilyMVExact

/-! # ANNS II.3.73–74. The connecting map is complex linear. Every lift computes it. -/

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

variable [LocallyCompactSpace X]

variable (h : U ⊔ V = ⊤)

theorem connecting_of_lift (q : ℕ)
    (c : D.relCycles ⊤ q) (u : D.Term (withinOpen U) q) (v : D.Term (withinOpen V) q)
    (he : u.val - v.val = c.val.val) :
    ∃ z : D.relCycles (U ⊓ V) (q+1), z.val.val = D.δ q u.val ∧ z.val.val = D.δ q v.val ∧
      D.connecting k h q (D.relClass ⊤ q c) = D.relClass (U ⊓ V) (q+1) z := by
  obtain ⟨z,hu,hv⟩ := D.common_derivative q c u v he
  exact ⟨z,hu,hv,D.connecting_class k h q c u v he z hu hv⟩

theorem connecting_smul (q : ℕ) (a : ℂ) (x : D.On ⊤ q) :
    D.connecting k h q (a • x) = a • D.connecting k h q x := by
  obtain ⟨c,rfl⟩ := D.relClass_surjective ⊤ q x
  obtain ⟨u,v,e⟩ := D.split_cycle h q c
  obtain ⟨z,hu,hv,hz⟩ := D.connecting_of_lift k h q c u v e
  rw [hz,← map_smul,← map_smul]
  refine D.connecting_class k h q (a • c) (a • u) (a • v) ?_ (a • z) ?_ ?_
  · exact (smul_sub a u.val v.val).symm.trans (congrArg (a • ·) e)
  · exact (congrArg (a • ·) hu).trans (map_smul (D.δ q) a _).symm
  · exact (congrArg (a • ·) hv).trans (map_smul (D.δ q) a _).symm

def boundary (q : ℕ) : D.On ⊤ q →ₗ[ℂ] D.On (U ⊓ V) (q+1) where
  toFun := D.connecting k h q
  map_add' := map_add _
  map_smul' := D.connecting_smul k h q

theorem boundary_lift (q : ℕ) (c : D.relCycles ⊤ q)
    (u : D.Term (withinOpen U) q) (v : D.Term (withinOpen V) q)
    (e : u.val - v.val = c.val.val) (z : D.relCycles (U ⊓ V) (q+1))
    (hu : z.val.val = D.δ q u.val) (hv : z.val.val = D.δ q v.val) :
    D.boundary k h q (D.relClass ⊤ q c) = D.relClass (U ⊓ V) (q+1) z :=
  D.connecting_class k h q c u v e z hu hv

end ANNS.ChapterII.LocalDeRham.Diagram
