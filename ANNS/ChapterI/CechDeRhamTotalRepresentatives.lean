module

public import ANNS.ChapterI.CechDeRhamAllDegrees
public import ANNS.ChapterI.FirstQuadrantSingles

/-! # Actual representative formulas for the all-degree comparison

Global forms enter at bidegree (0,m), and constant Cech cocycles enter at
(m,0). A total coboundary between these literal representatives computes
the comparison, making the Appendix's zig-zag formulas directly usable.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.CechDeRham
open FirstQuadrant

variable {E ι F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U : ι → Opens E)

def globalTotalCycle (m : ℕ) (a : OpenDeRham.cycles (F := F) (ambient U) m) :
    (signedDiagram (F := F) U).total.cycles m :=
  ⟨single (fun p q ↦ Cochain (F := F) U q p) 0 m (augmentation U m a.val),by
    constructor
    · change _ ∈ FirstQuadrant.diagonal (fun p q ↦ Cochain (F := F) U q p) m
      simpa using single_diagonal (fun p q ↦ Cochain (F := F) U q p) 0 m (augmentation U m a.val)
    · change (signedDiagram U).d (single _ 0 m (augmentation U m a.val))=0
      rw [(signedDiagram U).d_single]
      have H : differential U m 0 (augmentation U m a.val)=0 := by
        rw [augmentation_d,show OpenEuclideanForms.d (ambient U) a.val=0 from a.property,map_zero]
      change single (fun p q ↦ Cochain (F := F) U q p) 1 m (coboundary U m 0 (augmentation U m a.val))+
        single (fun p q ↦ Cochain (F := F) U q p) 0 (m+1) ((-1 : ℂ)^0 • differential U m 0 (augmentation U m a.val))=0
      rw [augmentation_closed,H,smul_zero,single_zero,single_zero,add_zero]⟩

def constantTotalCycle (m : ℕ) (a : NonnegativeCohomology.cycles (constantCoboundary (F := F) U) m) :
    (signedDiagram (F := F) U).total.cycles m :=
  ⟨single (fun p q ↦ Cochain (F := F) U q p) m 0 (constantCochain U m a.val),by
    constructor
    · change _ ∈ FirstQuadrant.diagonal (fun p q ↦ Cochain (F := F) U q p) m
      simpa using single_diagonal (fun p q ↦ Cochain (F := F) U q p) m 0 (constantCochain U m a.val)
    · change (signedDiagram U).d (single _ m 0 (constantCochain U m a.val))=0
      rw [(signedDiagram U).d_single]
      change single (fun p q ↦ Cochain (F := F) U q p) (m+1) 0 (coboundary U 0 m (constantCochain U m a.val))+
        single (fun p q ↦ Cochain (F := F) U q p) m 1 ((-1 : ℂ)^m • differential U 0 m (constantCochain U m a.val))=0
      rw [← constantCochain_coboundary,a.property,map_zero,constantCochain_closed,smul_zero,
        single_zero,single_zero,add_zero]⟩

def constantClassOf (m : ℕ) : NonnegativeCohomology.cycles (constantCoboundary (F := F) U) m →ₗ[ℂ]
    ConstantCohomology (F := F) U m := NonnegativeCohomology.classOf _ _ m

variable [FiniteDimensional ℝ E] [CompleteSpace F]

omit [CompleteSpace F] in
theorem globalGeneralTotal_classOf (m : ℕ) (a : OpenDeRham.cycles (F := F) (ambient U) m) :
    globalGeneralTotalEquiv U m (OpenDeRham.classOf (ambient U) m a)=
      (signedDiagram U).total.classOf (signedDiagram U).d_square m (globalTotalCycle U m a) := by
  change Submodule.Quotient.mk _=Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  exact flip_single (fun p q ↦ Cochain (F := F) U p q) m 0 (augmentation U m a.val)

variable (hU : ∀ m (t : Fin (m+1) → ι),(intersection U t : Set E).Nonempty → ContractibleSpace (intersection U t))

theorem constantGeneralTotal_classOf (m : ℕ)
    (a : NonnegativeCohomology.cycles (constantCoboundary (F := F) U) m) :
    constantGeneralTotalEquiv U hU m (constantClassOf U m a)=
      (signedDiagram U).total.classOf (signedDiagram U).d_square m (constantTotalCycle U m a) := rfl

theorem deRhamCech_eq_iff_boundary (m : ℕ) (a : OpenDeRham.cycles (F := F) (ambient U) m)
    (z : NonnegativeCohomology.cycles (constantCoboundary (F := F) U) m) :
    deRhamCechEquiv U hU m (OpenDeRham.classOf (ambient U) m a)=constantClassOf U m z ↔
      ∃ b : (signedDiagram (F := F) U).total.space ((m : ℤ)-1),
        (signedDiagram U).d b.val=(constantTotalCycle U m z).val-(globalTotalCycle U m a).val := by
  rw [← (constantGeneralTotalEquiv U hU m).injective.eq_iff,deRhamCechEquiv_via_total,
    globalGeneralTotal_classOf,constantGeneralTotal_classOf]
  constructor
  · intro H
    obtain ⟨b,hb⟩ := (Submodule.Quotient.eq _).mp H.symm
    exact ⟨b,congrArg Subtype.val hb⟩
  · rintro ⟨b,hb⟩
    apply Eq.symm
    apply (Submodule.Quotient.eq _).mpr
    exact ⟨b,Subtype.ext hb⟩

end ANNS.CechDeRham
