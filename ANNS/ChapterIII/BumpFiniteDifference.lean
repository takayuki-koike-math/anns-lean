module

public import ANNS.ChapterIII.BumpEvaluation

/-! # ANNS III.2.181. Finite codimension on spaces of functions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge

open Oka Oka.Transfer Oka.Stein Oka.Grauert
open Set Filter ComplexTangent
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {f : C(U,ℂ)}
variable {x : X} {K L : Set X} {r : ℝ}
open ANNS.ChapterIII.Bumping.Support
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A)
open Oka.Grauert.AnalyticSpace
open scoped ANNS.ChapterIII.SectionTopology

theorem mapped_range (U V : Opens X) :
    Submodule.map (sections a (U ⊓ V)).toLinearMap
      (LinearMap.range (diff (X := ofReduced a) (unitSheaf a) U V)) =
    LinearMap.range (difference a U V).toLinearMap := by
  ext x
  constructor
  · rintro ⟨_,⟨⟨s,t⟩,rfl⟩,rfl⟩
    exact ⟨_,(difference_sections a s t).symm⟩
  rintro ⟨⟨f,g⟩,rfl⟩
  obtain ⟨s,rfl⟩ := (sections a U).surjective f
  obtain ⟨t,rfl⟩ := (sections a V).surjective g
  exact ⟨_,⟨(s,t),rfl⟩,difference_sections a s t⟩

def FiniteCodim {F : Type} [AddCommGroup F] [Module ℂ F] (p : Submodule ℂ F) : Prop :=
  FiniteDimensional ℂ (F ⧸ p)

/-- Finite codimension follows on the reduced space of functions,
    without any topological assertion about the connecting map. -/
theorem finite_difference (z : Controlled A (U ⊔ V)) :
    FiniteCodim (F := ↥(space a (U ⊓ V))) (LinearMap.range (difference a U V).toLinearMap) := by
  let _ : SectionTopology.Cech.Models (X := ofReduced a) (unitSheaf a) := ⟨a.coherent⟩
  obtain ⟨W,r,i⟩ := z.enlarge
  let _ := atOpenScalars (X := ofReduced a) (unitSheaf a) (U ⊔ V) 1
  have k : FiniteDimensional ℂ (atOpen (X := ofReduced a) (unitSheaf a) (U ⊔ V) 1) :=
    (Bumping.finite (X := ofReduced a) (unitSheaf a) z.local_stein z.compact i r
      (show 0 < 1 by decide)).1
  let _ := diff_finite (X := ofReduced a) (M := unitSheaf a) (U := U) (V := V) k
  unfold FiniteCodim
  exact Module.Finite.equiv (Submodule.Quotient.equiv _ _ (sections a (U ⊓ V))
    (mapped_range a U V))

end ANNS.ChapterIII.Bumping.Runge



