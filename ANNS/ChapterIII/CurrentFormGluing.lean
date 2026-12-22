module

public import ANNS.ChapterIII.CurrentDisplayPasting

/-! # ANNS III.2.114. The sheaf gluing property for currents with values in a holomorphic bundle -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open Plurisubharmonic.PotentialCurrent AnalyticGeometry.Integration.Restriction

namespace Display

variable (a b c : P.Display)

open LocalDolbeault.Patching

variable {ι : Type} (Q : ι → Opens X) (s : ∀ j,P.CurrentForm (Q j) p q)

theorem paste_compatible (ha : a.base ≤ iSup Q) (h : a.base ≤ b.base)
    (v : DistributionColumn a.domain r) (w : DistributionColumn b.domain r)
    (hv : ∀ j,(a.cut (Q j)).transformCurrent a (a.cut_le _) v = a.takeColumn (s j))
    (hw : ∀ j,(b.cut (Q j)).transformCurrent b (b.cut_le _) w = b.takeColumn (s j)) :
    v = a.transformCurrent b h w := by
  apply a.local_column_ext Q ha
  intro j
  have hab : (a.cut (Q j)).base ≤ (b.cut (Q j)).base := inf_le_inf_right _ h
  have he := (s j).change _ _ (a.cut_in (Q j)) (b.cut_in (Q j)) hab
  change a.takeColumn (s j) = (a.cut _).transformCurrent (b.cut _) hab (b.takeColumn (s j)) at he
  rw [hv j,he,← hw j,transformCurrent_comp,transformCurrent_comp]

theorem paste_restrict (j : ι) (ha : a.base ≤ Q j) (v : DistributionColumn a.domain r)
    (hv : (a.cut (Q j)).transformCurrent a (a.cut_le _) v = a.takeColumn (s j)) :
    v = (s j).val ⟨a,ha⟩ := by
  have e : a.base ≤ (a.cut (Q j)).base := le_inf le_rfl ha
  have he := (s j).change a _ ha (a.cut_in (Q j)) e
  change _ = a.transformCurrent _ e (a.takeColumn (s j)) at he
  rw [he,← hv,transformCurrent_comp,transformCurrent_self]

theorem glue (hs : Agrees Q s) :
    ∃! w : P.CurrentForm (iSup Q) p q,∀ j,P.restrictCurrent p q (le_iSup Q j) w = s j := by
  choose v hv he using fun a : P.Inside (iSup Q) ↦ a.val.paste_column Q s hs a.property
  have hm : P.CurrentMatching v :=
    fun a b ha hb h ↦ a.paste_compatible b Q s ha h _ _ (he ⟨a,ha⟩) (he ⟨b,hb⟩)
  let w : P.CurrentForm (iSup Q) p q := ⟨v,hm,fun a ha ↦ hv ⟨a,ha⟩⟩
  refine ⟨w,?_,?_⟩
  · intro j
    exact CurrentForm.ext fun a ha i ↦ congrFun
      (a.paste_restrict Q s j ha _ (he ⟨a,ha.trans (le_iSup Q j)⟩ j)) i
  intro z hz
  apply CurrentForm.ext
  intro a ha i
  refine congrFun (a.local_column_ext Q ha ?_ : z.val ⟨a,ha⟩ = v ⟨a,ha⟩) i
  intro j
  rw [he ⟨a,ha⟩ j,← z.change _ a ((a.cut_in _).trans (le_iSup Q j)) ha (a.cut_le _)]
  exact congrArg a.takeColumn (hz j)

end Display

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
