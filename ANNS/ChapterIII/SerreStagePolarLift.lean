module

public import ANNS.ChapterIII.SerreBaireStage

/-! # ANNS III.2.132. Bounded lifts of polars from a single stage. -/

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
variable {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X]

/-- Every unit polar is covered by the image of a von Neumann bounded set. -/
def LiftsPolars (T : Y →ₗ[ℂ] StrongDual ℂ X) : Prop :=
  ∀ (p : Seminorm ℂ X) (h : Continuous p),
    ∃ D : Set Y, IsVonNBounded ℂ D ∧ unitPolar p h ⊆ T '' D

variable [PolynormableSpace ℂ X]

include cov in
theorem cover_polar_in_stage (T : Y →ₗ[ℂ] StrongDual ℂ X) (c : Continuous T)
    (s : Surjective T) (d : IsSchwartz X)
    (p : Seminorm ℂ X) (h : Continuous p) :
    ∃ (i : ℕ) (L : Set (F i)), IsVonNBounded ℂ L ∧ unitPolar p h ⊆ T '' (a i '' L) := by
  obtain ⟨q,b,K,t,e⟩ := d.polar_cover p h
  rw [e]
  exact lift_through_stage (B := Polar q) (Z := StrongDual ℂ X) a cov ⟨T,c⟩ s (polarMap q b) t

include cov in
theorem liftsPolars_of_cover (T : Y →ₗ[ℂ] StrongDual ℂ X) (c : Continuous T)
    (s : Surjective T) (d : IsSchwartz X) : LiftsPolars T := by
  intro p h
  obtain ⟨i,L,b,e⟩ := cover_polar_in_stage a cov T c s d p h
  exact ⟨_,b.image (a i),e⟩

end ANNS.ChapterIII.SupportDuality

