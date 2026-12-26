module

public import ANNSUedaBridge.JetCohomologyCanonical
public import ANNS.ChapterII.TowerDimension

/-! # ANNS IV.2.28. Leray comparison compatible with every projection -/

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

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
open FormalModules ANNS.ChapterIV
namespace JetCohomology

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y : TopCat.{0}} {ι : Type} {R : LocRingSpC} {M N : Sh R}


variable (D : ℕᵒᵖ ⥤ AbSheaf X) (U : ι → Opens X)

theorem ml_cech (hu : iSup U = ⊤) (h : ∀ i, Leray (D.obj i) U) (q : ℕ)
    (m : Towers.ML (D ⋙ groups X q)) : Towers.ML (D ⋙ Towers.classes U q) := by
  let v := Functor.whiskerLeft D (fromCech U hu q)
  have : ∀ i, IsIso (v.app i) := fun i => theorem_3_79_ii (h i) q
  have : IsIso v := NatIso.isIso_of_isIso_app _
  exact Towers.ml_quotient (inv v) m

theorem post_successor (h : ∀ i, Leray (D.obj i) U) (l : Leray (limit D) U)
    (sur : ∀ n, Towers.ML (D ⋙ Towers.cochains U n)) (q : ℕ)
    (m : Towers.ML (D ⋙ groups X q)) : IsIso (limit.post D (groups X (q+1))) := by
  apply post_transfer D (fromCech U l.1 (q+1)) (theorem_3_79_ii l _)
    (fun i => theorem_3_79_ii (h i) _)
  exact Towers.compare_iso_local U D q l.1 (sur q) (fun p _ => sur p)
    (ml_cech D U l.1 h q m)

theorem post_all (h : ∀ i, Leray (D.obj i) U) (l : Leray (limit D) U)
    (sur : ∀ n, Towers.ML (D ⋙ Towers.cochains U n))
    (m : ∀ q, Towers.ML (D ⋙ groups X q)) (q : ℕ) :
    IsIso (limit.post D (groups X q)) := by
  cases q with
  | zero => exact post_zero D
  | succ q => exact post_successor D U h l sur q (m q)

end JetCohomology
end ANNS.ChapterIV.SteinLimit
