module

public import ANNS.ChapterII.InfinitySequence

/-! # ANNS II.3.72–73. Two useful tests requiring no colimit computations. -/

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

open OpenDerived (evaluate intrinsic asComplex localModel wholeModel Computes resMap)
open CompactMV.Intrinsic.Elements (classOf)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69
variable (D : Diagram E X) {F : SheafOfModules.{0} (Coeff X)} {a : F ⟶ D.K.X 0}
    (k : LocalResolution (Coeff X) (localToSmooth 𝓘(ℝ,E) X ⊤) D.K a)


open CompactSequence (outside reverse)
set_option maxRecDepth 4096

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [SigmaCompactSpace X] in
theorem germ_vanishes (q : ℕ) (x : D.Cohomology q) :
    D.germ q x = 0 ↔ ∃ C : Compacts X, D.openRestrict (le_top : outside C ≤ ⊤) q x = 0 := by
  constructor
  · intro h
    have he : D.endLeg ⊥ q (D.openRestrict le_top q x) = D.endLeg ⊥ q 0 :=
      (D.germ_eq ⊥ q x).symm.trans (h.trans (map_zero _).symm)
    obtain ⟨C,i,j,e⟩ := (D.endLeg_eq q ⊥ ⊥ _ _).mp he
    exact ⟨C,(D.openRestrict_comp le_top (reverse i) q x).symm.trans (e.trans (map_zero _))⟩
  · rintro ⟨C,h⟩
    rw [germ_eq D C, h, map_zero]

include k in
theorem compact_lift_iff (q : ℕ) (x : D.Cohomology q) :
    (∃ y, D.forget q y = x) ↔
      ∃ C : Compacts X, D.openRestrict (le_top : outside C ≤ ⊤) q x = 0 :=
  (D.germ_zero k q x).symm.trans (D.germ_vanishes q x)

theorem extend_iff (C : Compacts X) (q : ℕ) (x : D.OpenCohomology (outside C) q) :
    D.endBoundary k q (D.endLeg C q x) = 0 ↔
      ∃ (L : Compacts X) (i : C ⟶ L) (y : D.Cohomology q),
        D.openRestrict (le_top : outside L ≤ ⊤) q y = D.openRestrict (reverse i) q x := by
  rw [endBoundary_zero]
  constructor
  · rintro ⟨y,h⟩
    rw [germ_eq D C,endLeg_eq] at h
    obtain ⟨L,i,j,e⟩ := h
    exact ⟨L,j,y,(D.openRestrict_comp le_top (reverse i) q y).symm.trans e⟩
  · rintro ⟨L,i,y,e⟩
    exact ⟨y,(D.germ_eq L q y).trans ((congrArg (D.endLeg L q) e).trans (D.endLeg_comp i q x))⟩

include k in
theorem ordinary_primitive_iff (q : ℕ) (x : D.CompactCohomology (q+1)) :
    D.forget (q+1) x = 0 ↔
      ∃ (b : (D.P q).obj ⊤) (z : D.CompactCycles (q+1)), z.val.val = D.δ q b ∧
        D.compactClass (q+1) z = x := by
  rw [D.compact_kernel k]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨l⟩ := D.endLift_exists q y
    exact ⟨l.b,l.z,l.derivative,(D.endBoundary_lift k q y l).symm⟩
  · rintro ⟨b,z,hz,rfl⟩
    obtain ⟨C,hC⟩ := ((D.w (q+1)).compact_iff z.val.val).mp z.val.property
    have hc : D.dOpen (outside C) q (D.restrictOpen le_top q b) = 0 :=
      (D.restrict_d le_top q b).symm.trans ((congrArg
        (D.restrictOpen (le_top : outside C ≤ ⊤) (q+1)) hz.symm).trans hC)
    let s : D.OpenCycles (outside C) q := ⟨_,hc⟩
    exact ⟨_,D.endBoundary_class k C q s b rfl z hz⟩

end ANNS.ChapterII.LocalDeRham.Diagram
