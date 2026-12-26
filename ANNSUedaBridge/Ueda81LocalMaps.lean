module

public import ANNSUedaBridge.Ueda81FirstComparison

/-! # ANNS IV.8.1. Local lifts on arbitrary opens, with their actual linear action. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
variable {J K I : Type} {Ω Ψ : Set X} {m n : ℕ}
    {A : System C J Ω} {B : System C K Ψ} {ι : K → J}

namespace System

namespace FlatData
open CategoryTheory.Limits Opposite
variable {D : FlatData C J} {F : D.DefiningMap n}
    {V W T : Opens C} {U : I → Opens C}


/-- An ambient-linear lift of the given sheaf map on V.
The components on all subopens commute with restriction. -/
structure LiftOn (F : D.DefiningMap n) (V : Opens C) where
  app : ∀ {W : Opens C}, W ≤ V → D.extension.group W →+ (idealJets C (n+1)).group W
  natural : ∀ {T W : Opens C} (l : T ≤ W) (h : W ≤ V) (a : D.extension.group W),
    app (l.trans h) (D.extension.resHom (homOfLE l) a) =
      (idealJets C (n+1)).resHom (homOfLE l) (app h a)
  linear : ∀ {W : Opens C} (h : W ≤ V) (b : ambient W) (a : D.extension.group W),
    app h (D.scale b a) = jetScale b (app h a)
  lifts : ∀ {W : Opens C} (h : W ≤ V) (a : D.extension.group W),
    cutJet (app h a) (Nat.le_succ n) = F.val.apply a

/-- The canonical map of the source to the conormal sheaf. -/
def conormal (D : FlatData C J) (a : D.extension.group V) (p : V) : Graded.Piece p.val 0 :=
  ⟨(D.firstMorphism.apply a).val p,reduces _ p⟩

namespace LiftOn

variable (L : LiftOn F V)

theorem restrict_value (l : T ≤ W) (h : W ≤ V) (a : D.extension.group W) (p : T) :
    (L.app (l.trans h) (D.extension.resHom (homOfLE l) a)).val p =
      (L.app h a).val ⟨p.val,l p.property⟩ :=
  congrArg (fun s : (idealJets C (n+1)).group T => s.val p) (L.natural l h a)

theorem localFrame_value (l : T ≤ W) (h : W ≤ V) (i : J)
    (hi : W ≤ D.line.patches C i) (p : T) :
    (L.app (l.trans h) (D.localFrame i (l.trans hi))).val p =
      (L.app h (D.localFrame i hi)).val ⟨p.val,l p.property⟩ :=
  L.restrict_value l h (D.localFrame i hi) p

theorem reduces_value (h : W ≤ V) (a : D.extension.group W) (p : W) :
    lower p.val (n+1) ((L.app h a).val p) = (F.val.apply a).val p :=
  congrArg (fun s : (idealJets C n).group W => s.val p) (L.lifts h a)

theorem on_scale (h : W ≤ V) (b : ambient W) (a : D.extension.group W) (p : W) :
    (L.app h (D.scale b a)).val p = Ideal.Quotient.mk _ (b.val p) * (L.app h a).val p := by
  rw [L.linear]
  rfl

end LiftOn

/-- On every common subopen, cᵢⱼ sends the reduction of a section x to
ψⱼ(x)−ψᵢ(x). There is no choice of coordinates in this condition. -/
def Difference (L : ∀ i,LiftOn F (U i)) (c : Cycle (Graded.homSheaf C n) U) : Prop :=
  ∀ (i j : I) (V : Opens C) (hi : V ≤ U i) (hj : V ≤ U j)
    (a : D.extension.group V) (p : V),
      (c.val i j p.val (hi p.property) (hj p.property) (D.conormal a p)).val =
        ((L j).app hj a).val p - ((L i).app hi a).val p

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
