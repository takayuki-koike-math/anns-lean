module

public import ANNS.ChapterIII.FlatFineOne
public import ANNS.ChapterIII.DolbeaultFineResolutions
public import ANNS.ChapterIII.FormGluing

/-! # ANNS V.4.7. Holomorphic differences and their global Dolbeault form -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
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
open ANNS.ChapterII.LocalDeRham

abbrev Edges (P : Presentation A V r) (U : J → Opens X) :=
  ∀ i j, P.Form (U i ⊓ U j) 0 0

def Closed (a : Edges P U) : Prop :=
  ∀ i j k (W : Opens X) (f : W ≤ U i) (g : W ≤ U j) (h : W ≤ U k),
    P.restrictForm 0 0 (le_inf g h) (a j k) - P.restrictForm 0 0 (le_inf f h) (a i k) +
      P.restrictForm 0 0 (le_inf f g) (a i j) = 0

def Splits (a : Edges P U) (s : ∀ i, P.Form (U i) 0 0) : Prop :=
  ∀ i j, P.restrictForm 0 0 inf_le_right (s j) - P.restrictForm 0 0 inf_le_left (s i) = a i j

def Analytic (a : Edges P U) : Prop :=
  ∀ i j, P.dbar _ 0 0 (a i j) = 0

theorem smooth_split [T2Space X] [SigmaCompactSpace X] (b : A.Pure n)
    (cover : iSup U = ⊤) {a : Edges P U} (closed : Closed a) :
    ∃ s, Splits a s := by
  let := b.charted
  let := b.real ∞
  let := A.locallyCompact
  exact split_fine (weightA P b 0 0).term cover (fineA P b 0 0) a closed

theorem glue_top (cover : iSup U = ⊤) (s : ∀ i, P.Form (U i) p q) (hs : Form.Agrees U s) :
    ∃! z : P.Form ⊤ p q, ∀ i, P.restrictForm p q le_top z = s i := by
  have key (T : Opens X) (e : iSup U = T) :
      ∃! z : P.Form T p q, ∀ i, P.restrictForm p q ((le_iSup U i).trans e.le) z = s i := by
    subst T
    exact Form.glue U s hs
  exact key ⊤ cover

theorem dbar_patch {a : Edges P U} (ha : Analytic a) (cover : iSup U = ⊤)
    {s : ∀ i, P.Form (U i) 0 0} (hs : Splits a s) :
    ∃ η : P.Form ⊤ 0 1, P.dbar ⊤ 0 1 η = 0 ∧
      ∀ i, P.restrictForm 0 1 le_top η = P.dbar (U i) 0 0 (s i) := by
  have e : Form.Agrees U (fun i => P.dbar _ 0 0 (s i)) := by
    intro i j
    rw [P.dbar_restrict,P.dbar_restrict]
    apply Eq.symm
    rw [← sub_eq_zero,← map_sub,hs i j,ha i j]
  obtain ⟨η,hη,_⟩ := glue_top cover _ e
  refine ⟨η,?_,hη⟩
  have z : Form.Agrees U (fun i => (0 : P.Form (U i) 0 2)) := by
    intro i j
    rw [map_zero,map_zero]
  apply (glue_top cover _ z).unique
  · intro i
    rw [P.dbar_restrict,hη,P.dbar_square]
  · exact fun i => map_zero _

end ANNS.ChapterIII.FlatPrimitive
