module

public import ANNS.ChapterIII.OhsawaWeakRange
public import ANNS.ChapterIII.OhsawaFiniteDolbeault

/-! # ANNS III.2.196. Closedness of exact classes in a Banach subspace. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1770000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.ClosedRange

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4800
open Filter Set Function Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {V Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]

variable {ι R : Type} [AddCommGroup R] [Module ℂ R]

theorem closed_exact [CompleteSpace E] [FiniteDimensional ℂ R]
    (D : V →ₗ[ℂ] Y) (C : Submodule ℂ Y) (A : E →ₗ[ℂ] C) (π : C →ₗ[ℂ] R)
    (hp : Surjective π) (hb : ∀ z, π z = 0 ↔ ∃ u, D u = (z : Y))
    (e : ι → Y →ₗ[ℂ] ℂ) (sep : Separating e) (s : WeakSums D e)
    (obs : ∀ i, Continuous ((e i).comp (C.subtype.comp A))) :
    IsClosed {z : E | ∃ u, D u = (A z : Y)} := by
  let b := (Module.finBasis ℂ R).equivFun
  let L := b.toLinearMap.comp π
  have surj : Surjective L := b.surjective.comp hp
  obtain ⟨J,hJ⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  have r (w) : L (J w) = w := LinearMap.congr_fun hJ w
  have d (z) : L z = 0 ↔ ∃ u, D u = (z : Y) := by
    change b (π z) = 0 ↔ _
    rw [map_eq_zero_iff _ b.injective,hb]
  let f := L.comp A
  have t (z) : ∃ u, D u = (↑(A z - J (f z)) : Y) := (d _).mp (by
    rw [map_sub,r]; exact sub_self _)
  choose u hu using t
  have c : Continuous f := by
    apply continuous_lift D (C.subtype.comp A) (C.subtype.comp J) f e sep s obs u
    · exact fun z => (hu z).symm
    · intro z w v h
      have k := (d (A z - J w)).mpr ⟨v,h.symm⟩
      rw [map_sub,r,sub_eq_zero] at k
      exact k
  have eq : {z : E | ∃ u, D u = (A z : Y)} = {z | f z = 0} :=
    Set.ext fun z => (d (A z)).symm
  rw [eq]
  exact isClosed_eq c continuous_const

theorem finite_exact [CompleteSpace E] [FiniteDimensional ℂ R]
    (D : V →ₗ[ℂ] Y) (C : Submodule ℂ Y) (A : E →ₗ[ℂ] C) (π : C →ₗ[ℂ] R)
    (hp : Surjective π) (hb : ∀ z, π z = 0 ↔ ∃ u, D u = (z : Y))
    (e : ι → Y →ₗ[ℂ] ℂ) (sep : Separating e) (s : WeakSums D e)
    (obs : ∀ i, Continuous ((e i).comp (C.subtype.comp A))) {x : E}
    (hx : x ∈ closure {z : E | ∃ u, D u = (A z : Y)}) :
    ∃ u, D u = (A x : Y) := by
  rwa [(closed_exact D C A π hp hb e sep s obs).closure_eq] at hx

end ANNS.ChapterIII.Ohsawa.ClosedRange
