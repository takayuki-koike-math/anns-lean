module

public import ANNS.ChapterIII.QuotientModelSheaf

/-! # The quotient sheaf of functions and the holomorphic quotient projection. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4700

open Set Filter Function Topology TopologicalSpace CategoryTheory Opposite
open scoped Classical Topology
namespace ANNS.ChapterIII.SteinCover.QuotientModel
open Oka.Grauert Oka.Stein Oka.Transfer

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Functions X} {B : Functions Y} {C : Functions Z}
    {m : TopCat.of X ⟶ TopCat.of Y}
    {U : Opens X} {V W : Opens Y}


def over (m : TopCat.of X ⟶ TopCat.of Y) (V : Opens Y) (x : pre m V) : V :=
  ⟨m x,x.property⟩

theorem quotient_open (ho : IsOpenMap m) (hs : Surjective m) (V : Opens Y) :
    IsQuotientMap (over m V) := by
  have hc : Continuous (over m V) :=
    (m.hom.continuous.comp continuous_subtypeVal).subtype_mk _
  have h : IsOpenMap (over m V) := by
    apply V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap_iff.mpr
    exact ho.comp (pre m V).isOpen.isOpenMap_subtypeVal
  apply h.isQuotientMap hc
  intro y
  obtain ⟨x,hx⟩ := hs y.val
  exact ⟨⟨x,show m x ∈ V by rw [hx]; exact y.property⟩,Subtype.ext hx⟩

variable (A) (ho : IsOpenMap m) (hs : Surjective m)

def target : Functions Y where
  R := sheaf A m
  ev y := evaluate A m y
  res _ _ _ := rfl
  ext := by
    intro V s t h
    change (show functions A m V from s) = (show functions A m V from t)
    exact Subtype.ext (funext h)
  cont := by
    intro V s
    apply (quotient_open ho hs V).continuous_iff.mpr
    obtain ⟨a,ha⟩ := (show functions A m V from s).property
    exact (A.cont a).congr (fun x => ha x)

def projection : Map A (target A ho hs) m :=
  Map.ofPull fun D s => (show functions A m D from s).property

end ANNS.ChapterIII.SteinCover.QuotientModel
