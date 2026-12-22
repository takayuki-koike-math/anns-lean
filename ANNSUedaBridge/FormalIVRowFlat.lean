module

public import ANNSUedaBridge.FormalIVRowRepresentative
public import ANNSUedaBridge.FormalIVRelationMap

/-! # ANNS IV.2.14. Flatness of compact restriction from solutions over Stein subopens -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Oka.Grauert Oka.Stein
open Oka.Transfer (rst rst_rst)
namespace Near
variable {R : LocRingSpC} {K L : Set R.space} {U V W : Opens R.space}
variable {M : SheafOfModules.{0} (ComplexGeometry.structureSheaf R)} {I : Type} [Fintype I]

variable {h : IsComplexSpace R}

/-- Relations on smaller Stein opens come from the original open set.
Only the row is fixed before choosing the neighbourhood. -/
def SolvesNear (h : IsComplexSpace R) (K : Set R.space) (a : I → Ringed.Sections R.space U) :
    Prop :=
  ∃ (V : Opens R.space) (j : V ≤ U), K ⊆ (V : Set R.space) ∧
    ∀ (W : Opens R.space) (l : W ≤ V), SteinOpen (ThickModel.functions h) W →
      ∀ x : I → Ringed.Sections R.space W,
        row (openCut (l.trans j) ∘ a) x = 0 → Generated (openCut (l.trans j)) a x

namespace SteinAround
variable (k : SteinAround h K)
include k

theorem generated {a : I → Ringed.Sections R.space U} {x : I → Sec R K}
    (i : K ⊆ L) (u : L ⊆ (U : Set R.space)) (d : SolvesNear h K a)
    (e : row (restrict i ∘ (ofOpen u ∘ a)) x = 0) :
    Generated (restrict i) (ofOpen u ∘ a) x := by
  obtain ⟨V,j,v,b⟩ := d
  obtain ⟨W,l,w,c,t,rfl,g⟩ := k.equation (a := a) (x := x) (i.trans u) j v e
  exact (b W l c t g).map (ofOpen u) (ofOpen w)
    (fun y => (restrict_res w (l.trans j) y).trans (restrict_open i u y).symm)

theorem restrict_flat_of (l : SteinAround h L) (i : K ⊆ L)
    (p : ∀ {n : ℕ} {U : Opens R.space}, SteinOpen (ThickModel.functions h) U →
      K ⊆ (U : Set R.space) → ∀ a : Fin n → Ringed.Sections R.space U, SolvesNear h K a) :
    (restrict i).Flat := by
  apply flat_of_generates
  intro n a x e
  obtain ⟨U,u,b,f,rfl⟩ := l.stein_tuple a
  exact k.generated i u (p b (i.trans u) f) e

end SteinAround

end Near

end ANNS.ChapterIV.SteinLimit
