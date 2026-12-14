module

public import ANNS.ChapterI.CechDeRhamDegreeOne

/-! # I.8.54 in degree one on a Euclidean open cover

The actual global de Rham quotient is isomorphic to the literal constant Cech
kernel/range quotient. The open members are contractible and their pairwise
intersections are connected; no primitive, exactness or comparison is assumed.
Higher degrees and comparison with ordinary singular cohomology are separate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.CechDeRham

variable {E ι F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U : ι → Opens E)

theorem constantCochain_injective (q : ℕ) : Injective (constantCochain (F := F) U q) := by
  intro a b h
  funext t
  have hh := congrArg (fun c : Cochain (F := F) U 0 q ↦
    c t.val (tuplePoint U t) (fun i : Fin 0 ↦ i.elim0)) h
  rw [constantCochain_apply,constantCochain_apply] at hh
  simp only [OpenEuclideanForms.constantForm,
    OpenEuclideanForms.pack_apply_mem _ _ _ (tuplePoint_mem U t)] at hh
  change a t=b t at hh
  exact hh

abbrev ConstantCyclesOne := (constantCoboundary (F := F) U 1).ker

local instance : AddCommGroup (ConstantCyclesOne (F := F) U) := (ConstantCyclesOne (F := F) U).addCommGroup
local instance : Module ℂ (ConstantCyclesOne (F := F) U) := (ConstantCyclesOne (F := F) U).module
local instance : AddCommGroup (degreeOneDiagram (F := F) U).bottomCycles :=
  (degreeOneDiagram (F := F) U).bottomCycles.addCommGroup
local instance : Module ℂ (degreeOneDiagram (F := F) U).bottomCycles :=
  (degreeOneDiagram (F := F) U).bottomCycles.module

def constantBoundaryOne : ConstantCochain (F := F) U 0 →ₗ[ℂ] ConstantCyclesOne (F := F) U :=
  (constantCoboundary U 0).codRestrict _ (fun c ↦ LinearMap.congr_fun (constantCoboundary_square U 0) c)

abbrev ConstantH1 := ConstantCyclesOne (F := F) U ⧸ (constantBoundaryOne (F := F) U).range

def constantCyclesToEdge : ConstantCyclesOne (F := F) U →ₗ[ℂ]
    (degreeOneDiagram (F := F) U).bottomCycles :=
  ((constantCochain U 1).comp (ConstantCyclesOne (F := F) U).subtype).codRestrict _ (fun a ↦ by
    constructor
    · change coboundary U 0 1 (constantCochain U 1 a.val)=0
      rw [← constantCochain_coboundary,a.property,map_zero]
    · exact constantCochain_closed U 1 a.val)

theorem constantCyclesToEdge_injective : Injective (constantCyclesToEdge (F := F) U) := by
  intro a b h
  apply Subtype.ext
  exact constantCochain_injective U 1 (congrArg Subtype.val h)

variable (hU : ∀ t : Fin 2 → ι,IsPreconnected (intersection U t : Set E))

include hU in
theorem constantCyclesToEdge_surjective : Surjective (constantCyclesToEdge (F := F) U) := by
  intro x
  let a := columnZeroEquiv (F := F) U 1 hU ⟨x.val,x.property.2⟩
  have ha : constantCochain U 1 a=x.val :=
    congrArg Subtype.val ((columnZeroEquiv (F := F) U 1 hU).symm_apply_apply ⟨x.val,x.property.2⟩)
  have hda : constantCoboundary U 1 a=0 := by
    apply constantCochain_injective U 2
    rw [constantCochain_coboundary,ha,map_zero]
    exact x.property.1
  exact ⟨⟨a,hda⟩,Subtype.ext ha⟩

def constantCyclesEdgeEquiv : ConstantCyclesOne (F := F) U ≃ₗ[ℂ]
    (degreeOneDiagram (F := F) U).bottomCycles :=
  LinearEquiv.ofBijective (constantCyclesToEdge U)
    ⟨constantCyclesToEdge_injective U,constantCyclesToEdge_surjective U hU⟩

theorem constantCyclesEdgeEquiv_boundaries
    (hU₀ : ∀ t : Fin 1 → ι,IsPreconnected (intersection U t : Set E)) :
    (constantBoundaryOne (F := F) U).range.map (constantCyclesEdgeEquiv U hU).toLinearMap=
      (degreeOneDiagram (F := F) U).bottomBoundary.range := by
  ext c
  constructor
  · rintro ⟨a,⟨f,rfl⟩,rfl⟩
    refine ⟨⟨constantCochain U 0 f,constantCochain_closed U 0 f⟩,?_⟩
    apply Subtype.ext
    exact (constantCochain_coboundary U 0 f).symm
  · rintro ⟨u,rfl⟩
    let f := columnZeroEquiv (F := F) U 0 hU₀ u
    have hf : constantCochain U 0 f=u.val :=
      congrArg Subtype.val ((columnZeroEquiv (F := F) U 0 hU₀).symm_apply_apply u)
    refine ⟨constantBoundaryOne U f,⟨f,rfl⟩,?_⟩
    apply Subtype.ext
    change constantCochain U 1 (constantCoboundary U 0 f)=coboundary U 0 0 u.val
    rw [constantCochain_coboundary,hf]

def constantDegreeOneEdgeEquiv
    (hU₀ : ∀ t : Fin 1 → ι,IsPreconnected (intersection U t : Set E)) :
    ConstantH1 (F := F) U ≃ₗ[ℂ] (degreeOneDiagram (F := F) U).BottomH1 :=
  Submodule.Quotient.equiv _ _ (constantCyclesEdgeEquiv U hU)
    (constantCyclesEdgeEquiv_boundaries U hU hU₀)

variable [FiniteDimensional ℝ E] [CompleteSpace F]

def firstCohomologyComparison
    (hC : ∀ t : Fin 1 → ι,(intersection U t : Set E).Nonempty → ContractibleSpace (intersection U t))
    (hU₀ : ∀ t : Fin 1 → ι,IsPreconnected (intersection U t : Set E)) :
    OpenDeRham.Cohomology (F := F) (ambient U) 1 ≃ₗ[ℂ] ConstantH1 (F := F) U :=
  (globalDegreeOneComparison U hC).trans (constantDegreeOneEdgeEquiv U hU hU₀).symm

omit [FiniteDimensional ℝ E] [CompleteSpace F] [NormedSpace ℝ E] in
theorem intersection_preconnected_of_contractible {q : ℕ}
    (hC : ∀ t : Fin (q+1) → ι,(intersection U t : Set E).Nonempty → ContractibleSpace (intersection U t))
    (t : Fin (q+1) → ι) : IsPreconnected (intersection U t : Set E) := by
  by_cases ht : (intersection U t : Set E).Nonempty
  · let := hC t ht
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
  · rw [Set.not_nonempty_iff_eq_empty.mp ht]
    exact isPreconnected_empty

def firstCohomologyGoodCoverEquiv
    (hC : ∀ t : Fin 1 → ι,(intersection U t : Set E).Nonempty → ContractibleSpace (intersection U t)) :
    OpenDeRham.Cohomology (F := F) (ambient U) 1 ≃ₗ[ℂ] ConstantH1 (F := F) U :=
  firstCohomologyComparison U hU hC (intersection_preconnected_of_contractible U hC)

theorem firstCohomologyComparison_local_primitives
    (hC : ∀ t : Fin 1 → ι,(intersection U t : Set E).Nonempty → ContractibleSpace (intersection U t))
    (hU₀ : ∀ t : Fin 1 → ι,IsPreconnected (intersection U t : Set E))
    (a : OpenDeRham.cycles (F := F) (ambient U) 1) (u : Cochain (F := F) U 0 0)
    (hu : differential U 0 0 u=augmentation U 1 a.val)
    (c : ConstantCyclesOne (F := F) U) (hc : constantCochain U 1 c.val= -coboundary U 0 0 u) :
    firstCohomologyComparison (F := F) U hU hC hU₀ (OpenDeRham.classOf (ambient U) 1 a)=
      Submodule.Quotient.mk c := by
  have h := (degreeOneDiagram (F := F) U).comparison_representative (row_exact U 0 0)
    (constantCyclesToEdge U c) (-u) (by
      change coboundary U 0 0 (-u)=constantCochain U 1 c.val
      rw [map_neg,hc]) (globalCyclesToEdge U a) (by
      change augmentation U 1 a.val= -differential U 0 0 (-u)
      rw [map_neg,neg_neg,hu])
  apply (constantDegreeOneEdgeEquiv U hU hU₀).injective
  simp only [firstCohomologyComparison,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    globalDegreeOneComparison]
  apply (degreeOneEdgeEquiv U hC).injective
  rw [LinearEquiv.apply_symm_apply]
  exact h.symm

end ANNS.CechDeRham
