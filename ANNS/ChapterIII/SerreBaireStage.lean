module

public import ANNS.ChapterIII.SerrePullbackLift

/-! # ANNS III.2.132. A countable cover by images of Fréchet spaces. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 290000
open Set Function Filter Topology Bornology
open scoped Pointwise
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    {F : ℕ → Type} [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)]
    [∀ i, UniformSpace (F i)] [∀ i, IsUniformAddGroup (F i)]
    [∀ i, ContinuousSMul ℂ (F i)] [∀ i, PolynormableSpace ℂ (F i)]
    [∀ i, CompleteSpace (F i)] [∀ i, FirstCountableTopology (F i)]
    (a : ∀ i, F i →L[ℂ] Y) (cov : ∀ y, ∃ i, y ∈ range (a i))
variable {B : Type} [SeminormedAddCommGroup B] [T2Space B] [NormedSpace ℂ B] [CompleteSpace B]
variable {Z : Type} [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    [IsTopologicalAddGroup Z] [T2Space Z]

include cov in
theorem lift_through_stage (T : Y →L[ℂ] Z) (s : Surjective T) (g : B →L[ℂ] Z)
    {K : Set B} (t : TotallyBounded K) :
    ∃ (i : ℕ) (L : Set (F i)), IsVonNBounded ℂ L ∧ g '' K ⊆ T '' (a i '' L) := by
  classical
  have c : (⋃ i, g ⁻¹' range (T.comp (a i))) = univ := by
    refine eq_univ_iff_forall.mpr fun x => ?_
    obtain ⟨y,e⟩ := s (g x)
    obtain ⟨i,z,rfl⟩ := cov y
    exact mem_iUnion.mpr ⟨i,z,e⟩
  have nm : ∃ i, ¬ IsMeagre (g ⁻¹' range (T.comp (a i))) := by
    by_contra! f
    have h := isMeagre_iUnion f
    rw [c] at h
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty h
  obtain ⟨i,h⟩ := nm
  obtain ⟨L,b,d⟩ := lift_graph (T.comp (a i)) g h t
  exact ⟨i,L,b,by rw [image_image]; exact d⟩

include cov in
theorem lift_banach (T : Y →L[ℂ] Z) (s : Surjective T) (g : B →L[ℂ] Z)
    {K : Set B} (t : TotallyBounded K) :
    ∃ L : Set Y, IsVonNBounded ℂ L ∧ g '' K ⊆ T '' L := by
  obtain ⟨i,L,b,d⟩ := lift_through_stage a cov T s g t
  exact ⟨_,b.image (a i),d⟩

end ANNS.ChapterIII.SupportDuality
