module

public import Oka.AnalyticSpaceProjectionCriteria
public import Oka.AnalyticSpaceTensorCoherent

/-! Naturality in the tensor coefficient as a natural transformation and passage of all three tests to a retract. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Tensor BaseChange ProperImage


namespace Projection
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y}
variable {N N' : SheafOfModules.{0} Y.R} {M : SheafOfModules.{0} X.R} (q : ℕ)

def transformation (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) :
    Tensor.right ((image f q).obj M) ⟶ (pull f) ⋙ Tensor.right M ⋙ (image f q) where
  app N := arrow f N M q
  naturality N N' a := by
    have d := natural f q a (𝟙 M)
    rw [(image f q).map_id] at d
    exact d

section
variable {C D : Type*} [Category* C] [Category* D] {F H : C ⥤ D}
variable (η : F ⟶ H) {A B : C} (i : A ⟶ B) (r : B ⟶ A) (d : i ≫ r = 𝟙 A)
include d

theorem mono_of_summand [Mono (η.app B)] : Mono (η.app A) := by
  have t : F.map i ≫ F.map r = 𝟙 _ := by rw [← F.map_comp,d,F.map_id]
  have r' : Mono (F.map i ≫ F.map r) := t.symm ▸ inferInstanceAs (Mono (𝟙 (F.obj A)))
  have := mono_of_mono (F.map i) (F.map r)
  have b : Mono (η.app A ≫ H.map i) := by rw [← η.naturality]; infer_instance
  exact mono_of_mono _ (H.map i)

theorem epi_of_summand [Epi (η.app B)] : Epi (η.app A) := by
  have t : H.map i ≫ H.map r = 𝟙 _ := by rw [← H.map_comp,d,H.map_id]
  have r' : Epi (H.map i ≫ H.map r) := t.symm ▸ inferInstanceAs (Epi (𝟙 (H.obj A)))
  have := epi_of_epi (H.map i) (H.map r)
  have b : Epi (F.map r ≫ η.app A) := by rw [η.naturality]; infer_instance
  exact epi_of_epi (F.map r) _
end

variable (n : Coherent Y.R N)
include n

theorem of_split_mono (a : Mono (BaseChange.comparison f (Split.proj n) q M)) :
    Mono (arrow f N M q) := by
  let _ : Mono ((transformation f M q).app (directStructure (Split.proj n))) :=
    (change_mono (FibreProduct.canonical f (Split.proj n)) M q
      (Split.proper n) (finite_split n)).mpr a
  exact mono_of_summand (transformation f M q) (into n) (Tensor.back n) (into_back n)

theorem of_split_epi (a : Epi (BaseChange.comparison f (Split.proj n) q M)) :
    Epi (arrow f N M q) := by
  let _ : Epi ((transformation f M q).app (directStructure (Split.proj n))) :=
    (change_epi (FibreProduct.canonical f (Split.proj n)) M q
      (Split.proper n) (finite_split n)).mpr a
  exact epi_of_summand (transformation f M q) (into n) (Tensor.back n) (into_back n)

theorem of_split_iso (a : IsIso (BaseChange.comparison f (Split.proj n) q M)) :
    IsIso (arrow f N M q) := by
  let _ := of_split_mono (f := f) (M := M) q n (inferInstanceAs (Mono (BaseChange.comparison f (Split.proj n) q M)))
  let _ := of_split_epi (f := f) (M := M) q n (inferInstanceAs (Epi (BaseChange.comparison f (Split.proj n) q M)))
  exact isIso_of_mono_of_epi _
end Projection
end Oka.Grauert.AnalyticSpace
