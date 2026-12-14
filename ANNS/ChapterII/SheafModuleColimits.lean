/-
Adapted from AxiomMath/Stacks, commit 0fda22615cc667db43a1f335ab21abba659c976e,
StacksFrontier/Topology/Sheaves/Modules/Colimits.lean.
Upstream code is licensed under Apache-2.0; see ThirdPartyLicenses/mathlib-Apache-2.0.txt.
Modified for ANNS on 2026-12-08: extracted the required declarations, changed
namespace/imports, and removed Stacks registration attributes. The dependency
remains the ANNS pinned mathlib, not the upstream Stacks package.
-/
module

public import ANNS.ChapterII.SheafModuleCategory
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace
universe w' w u
namespace ANNS.ChapterII.SheafModules
variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

theorem preservesColimitsOfSize_sheafification :
    PreservesColimitsOfSize.{w', w} (PresheafOfModules.sheafification (𝟙 R.obj)) :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).leftAdjoint_preservesColimits

instance toSheaf_preservesColimits {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) :
    PreservesColimits (_root_.SheafOfModules.toSheaf.{u, u, u, u} O) := by
  let F := PresheafOfModules.sheafification (𝟙 O.obj)
  let adj : F ⊣ _ := PresheafOfModules.sheafificationAdjunction (𝟙 O.obj)
  have hF : PreservesColimits F := preservesColimitsOfSize_sheafification O
  have hP : PreservesColimits (PresheafOfModules.toPresheaf O.obj) := inferInstance
  have hS : PreservesColimits
      (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
    (sheafificationAdjunction (Opens.grothendieckTopology X)
      AddCommGrpCat.{u}).leftAdjoint_preservesColimits
  have hFT : PreservesColimits (F ⋙ _root_.SheafOfModules.toSheaf O) :=
    preservesColimits_of_natIso
      (PresheafOfModules.sheafificationCompToSheaf (𝟙 O.obj)).symm
  refine ⟨?_⟩
  intro J _
  refine ⟨?_⟩
  intro D
  refine ⟨?_⟩
  intro c hc
  let G := _root_.SheafOfModules.forget O ⋙ PresheafOfModules.restrictScalars (𝟙 O.obj)
  have e : (D ⋙ G) ⋙ F ≅ D :=
    NatIso.ofComponents (fun j => (asIso adj.counit).app (D.obj j)) (by
      intro i j f
      exact (asIso adj.counit).hom.naturality (D.map f))
  have h1 : PreservesColimit (D ⋙ G) F := hF.preservesColimitsOfShape.preservesColimit
  have h2 : PreservesColimit (D ⋙ G) (F ⋙ _root_.SheafOfModules.toSheaf O) :=
    hFT.preservesColimitsOfShape.preservesColimit
  have hpc : PreservesColimit ((D ⋙ G) ⋙ F) (_root_.SheafOfModules.toSheaf O) := by
    apply preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves F (colimit.isColimit (D ⋙ G)))
    exact isColimitOfPreserves (F ⋙ _root_.SheafOfModules.toSheaf O)
      (colimit.isColimit (D ⋙ G))
  have hD := preservesColimit_of_iso_diagram (_root_.SheafOfModules.toSheaf O) e
  exact ⟨isColimitOfPreserves (_root_.SheafOfModules.toSheaf O) hc⟩

end ANNS.ChapterII.SheafModules

