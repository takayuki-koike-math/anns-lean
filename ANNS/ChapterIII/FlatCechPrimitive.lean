module

public import ANNS.ChapterIII.FlatFormCocycle
public import ANNS.ChapterIII.FlatHarmonicCorrection

/-! # ANNS V.4.7. A smooth primitive in the kernel of the flat Hessian -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FlatPrimitive

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
open ANNS ANNS.ChapterII ComplexGeometry HolBundle Presentation Dolbeault ComplexTangent
open scoped Bundle ContDiff Manifold Topology
variable {X : Type} [TopologicalSpace X] {A : Atlas X}
variable {n r p q : ℕ} {J : Type} {U : J → Opens X} {W T : Opens X}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (H r) V)]
variable {P : Presentation A V r}
open Hodge ANNS.NonnegativeCohomology
variable {b : A.Pure n} (g : Fundamental.Metric b) (u : P.IsUnitaryFlat)
variable [CompactSpace X] [T2Space X]

def HessianZero (s : P.Form W 0 0) : Prop :=
  hol u.metric W (P.asMixed W 0 1 (P.dbar W 0 0 s)) = 0

omit [CompactSpace X] [T2Space X] in
theorem Splits.subtract {a : Edges P U} {s : ∀ i, P.Form (U i) 0 0}
    (hs : Splits a s) (v : P.Form ⊤ 0 0) :
    Splits a (fun i => s i - P.restrictForm 0 0 le_top v) := by
  intro i j
  rw [map_sub,map_sub]
  have e : P.restrictForm 0 0 (show U i ⊓ U j ≤ U j from inf_le_right)
      (P.restrictForm 0 0 le_top v) =
      P.restrictForm 0 0 inf_le_left (P.restrictForm 0 0 le_top v) := rfl
  rw [e,sub_sub_sub_cancel_right,hs i j]

theorem flat_primitive (hg : g.Kahler) (cover : iSup U = ⊤)
    {a : Edges P U} (ha : Analytic a) (hc : Closed a) :
    ∃ s, Splits a s ∧ ∀ i, HessianZero u (s i) := by
  obtain ⟨s,hs⟩ := smooth_split b cover hc
  obtain ⟨η,hη,he⟩ := dbar_patch ha cover hs
  obtain ⟨v,hv⟩ := harmonic_correction g u hg (q := 0) η hη
  refine ⟨_,hs.subtract v,?_⟩
  intro i
  unfold HessianZero
  rw [map_sub,← he i,← P.dbar_restrict,← map_sub]
  change P.restrictMixed (le_top : U i ≤ ⊤)
    (hol u.metric ⊤ (P.asMixed ⊤ 0 1 (η - P.dbar ⊤ 0 0 v))) = 0
  rw [hv,map_zero]

end ANNS.ChapterIII.FlatPrimitive
