module

public import Oka.AnalyticSpaceProjectionAdditive

/-! The individual projection formula for a coherent module is exactly the base-change test on its split square-zero extension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Tensor BaseChange


namespace Projection
variable {W X Y Z : AnalyticSpace} {f : X ⟶ Y}
variable {N N' : SheafOfModules.{0} Y.R} {M : SheafOfModules.{0} X.R} (q : ℕ)

open SplitExtension
variable (n : Coherent Y.R N)
include n

theorem split_mono :
    Mono (arrow f N M q) ↔ Mono (BaseChange.comparison f (Split.proj n) q M) := by
  refine ⟨fun a => ?_,of_split_mono q n⟩
  apply (change_mono (FibreProduct.canonical f (Split.proj n)) M q
    (Split.proper n) (finite_split n)).mp
  let η := transformation f M q
  let _ := additive ((image f q).obj M)
  let _ : Mono (η.app (SheafOfModules.unit Y.R)) := by
    have := unit q f M
    exact inferInstanceAs (Mono (arrow f (SheafOfModules.unit Y.R) M q))
  let _ : Mono (η.app N) := a
  exact mono_of_sum η (baseOut Y.T N) (baseIn Y.T N) (nilOut Y.T N) (nilIn Y.T N)
    (splitting Y.T N).id

theorem split_epi :
    Epi (arrow f N M q) ↔ Epi (BaseChange.comparison f (Split.proj n) q M) := by
  refine ⟨fun a => ?_,of_split_epi q n⟩
  apply (change_epi (FibreProduct.canonical f (Split.proj n)) M q
    (Split.proper n) (finite_split n)).mp
  let η := transformation f M q
  let _ := target_additive f M q
  let _ : Epi (η.app (SheafOfModules.unit Y.R)) := by
    have := unit q f M
    exact inferInstanceAs (Epi (arrow f (SheafOfModules.unit Y.R) M q))
  let _ : Epi (η.app N) := a
  exact epi_of_sum η (baseOut Y.T N) (baseIn Y.T N) (nilOut Y.T N) (nilIn Y.T N)
    (splitting Y.T N).id

theorem split_iso :
    IsIso (arrow f N M q) ↔ IsIso (BaseChange.comparison f (Split.proj n) q M) := by
  refine ⟨fun a => ?_,of_split_iso q n⟩
  let _ := (split_mono (f := f) (M := M) q n).mp inferInstance
  let _ := (split_epi (f := f) (M := M) q n).mp inferInstance
  exact isIso_of_mono_of_epi _
end Projection
end Oka.Grauert.AnalyticSpace
