module

public import ANNSUedaBridge.JetCohomologyLift

/-! # ANNS IV.2.28. Dimension shifting on an open, including the boundary in degree zero -/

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


theorem boundary_onto {S : ShortComplex (AbSheaf X)} (e : S.ShortExact) (n : ℕ)
    (v : Subsingleton (S.X₂.H (n+1))) : Surjective (Sheaf.H.δ e n (n+1) rfl) :=
  fun x => Sheaf.H.longSequence_exact₁ e x (v.elim _ _) rfl

theorem first_zero {S : ShortComplex (AbSheaf X)} (a : S.ShortExact)
    (v : Subsingleton (S.X₂.H 1)) (l : Surjective (S.g.hom.app (op ⊤))) :
    Subsingleton (S.X₁.H 1) := by
  let t := isTerminalTop (α := Opens X)
  let e := Sheaf.H.equiv₀ S.X₂ t
  let d := Sheaf.H.equiv₀ S.X₃ t
  have hz (x : S.X₁.H 1) : x = 0 := by
    obtain ⟨y,rfl⟩ := boundary_onto a 0 v x
    obtain ⟨s,hs⟩ := l (d y)
    have he : Sheaf.H.map S.g 0 (e.symm s) = y := by
      apply d.injective
      exact (Sheaf.H.equiv₀_naturality t S.g _).symm.trans
        ((congrArg (S.g.hom.app (op ⊤)) (e.apply_symm_apply s)).trans hs)
    rw [← he]
    exact DFunLike.congr_fun (congrArg (fun m => AddCommGrpCat.Hom.hom m)
      ((Sheaf.H.longSequence_exact a 0 1 rfl).zero 1)) (e.symm s)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem higher_zero {S : ShortComplex (AbSheaf X)} (e : S.ShortExact) (n : ℕ)
    (v : Subsingleton (S.X₂.H (n+1))) (r : Subsingleton (S.X₃.H n)) :
    Subsingleton (S.X₁.H (n+1)) := by
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := boundary_onto e n v x
  obtain ⟨b,rfl⟩ := boundary_onto e n v y
  rw [r.elim a b]

end JetCohomology
end ANNS.ChapterIV.SteinLimit
