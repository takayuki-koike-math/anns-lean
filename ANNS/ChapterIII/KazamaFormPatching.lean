module

public import ANNS.ChapterIII.KazamaFineDifferences
public import ANNS.ChapterIII.DolbeaultFineResolutions

/-! # ANNS III.2.203. Patching and splitting smooth bundle forms on two opens -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Potentials

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ComplexGeometry HolBundle Presentation Dolbeault ComplexTangent
open ANNS.ChapterII.LocalDeRham
open scoped Bundle ContDiff Manifold Topology
attribute [local instance] has_ext

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
variable {n r p q : ℕ} {U T W : Opens X}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (H r) V)]
variable (P : Presentation A V r)

variable [T2Space X] [SigmaCompactSpace X] (b : A.Pure n)

include b in
theorem smooth_difference (c : U ⊔ W = ⊤) (v : P.Form (U ⊓ W) p q) :
    ∃ (l : P.Form U p q) (r : P.Form W p q),
      P.restrictForm p q (inf_le_right : U ⊓ W ≤ W) r -
      P.restrictForm p q (inf_le_left : U ⊓ W ≤ U) l = v := by
  let := b.charted
  let := b.real ∞
  let := A.locallyCompact
  exact split_fine (weightA P b p q).term c (fineA P b p q) v

include b in
theorem smooth_patch (c : U ⊔ W = ⊤) (l : P.Form U p q) (r : P.Form W p q)
    (e : P.restrictForm p q (inf_le_right : U ⊓ W ≤ W) r =
      P.restrictForm p q (inf_le_left : U ⊓ W ≤ U) l) :
    ∃ v : P.Form ⊤ p q, P.restrictForm p q le_top v = l ∧ P.restrictForm p q le_top v = r := by
  let := b.charted
  let := b.real ∞
  exact MayerVietoris.glue_pair _ (weightA P b p q).term c l r e.symm

include b in
theorem smooth_ext (c : U ⊔ W = ⊤) (l r : P.Form ⊤ p q)
    (e : P.restrictForm p q (le_top : U ≤ ⊤) l = P.restrictForm p q le_top r)
    (d : P.restrictForm p q (le_top : W ≤ ⊤) l = P.restrictForm p q le_top r) : l = r := by
  let := b.charted
  let := b.real ∞
  exact MayerVietoris.eq_of_pair _ (weightA P b p q).term c l r e d

end ANNS.ChapterIII.Kazama.Potentials



