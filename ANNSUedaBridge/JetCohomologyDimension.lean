module

public import ANNSUedaBridge.JetCohomologyStabilization

/-! # ANNS IV.2.28. Cartan–Serre finiteness and complex linearity of the transitions -/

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


open Oka.Grauert.Serre

abbrev underlying (T : StageSystem R) : ℕᵒᵖ ⥤ AbSheaf R.space.toTopCat :=
  T ⋙ additive R

abbrev groupTower (T : StageSystem R) (q : ℕ) := underlying T ⋙ groups R.space.toTopCat q

abbrev action (T : StageSystem R) (q : ℕ) (i : ℕᵒᵖ) :
    Module ℂ ((groupTower T q).obj i) :=
  complexModule R.scalar (T.obj i) q

theorem linear (T : StageSystem R) (q : ℕ) :
    let _ := action T q
    LinearTransitions (groupTower T q) := by
  intro act i j f z x
  let g := (additive R).map (T.map f)
  change Sheaf.H.map g q (Sheaf.H.map (mult (T.obj i) (R.scalar z)) q x) =
    Sheaf.H.map (mult (T.obj j) (R.scalar z)) q (Sheaf.H.map g q x)
  rw [← Sheaf.H.map_comp_apply,← Sheaf.H.map_comp_apply]
  exact congrArg (fun t => Sheaf.H.map t q x) (mult_natural (R.scalar z) (T.map f))

theorem finite (h : IsComplexSpace R) (hm : Coherent M)
    (hs : IsCompact (Oka.Grauert.moduleSupport M)) (q : ℕ) :
    let _ := complexModule R.scalar M q
    FiniteDimensional ℂ (Sheaf.H ((additive R).obj M) q) := by
  let _ := complexModule R.scalar M q
  let _ := CartanSerre.scalarModule M R.scalar q
  have := CartanSerre.finite_of_support h hm hs q
  exact Module.Finite.equiv (CartanSerre.linearComparison M R.scalar q)

/-- The second Mittag-Leffler condition of (90). Only the supports need
to be compact, so the chosen representative need not be compact. -/
theorem ml_groups (T : StageSystem R) (h : IsComplexSpace R)
    (hm : ∀ i, Coherent (T.obj i)) (hs : ∀ i, IsCompact (Oka.Grauert.moduleSupport (T.obj i)))
    (q : ℕ) : Towers.ML (groupTower T q) := by
  let _ := action T q
  exact ml_finite (groupTower T q) (linear T q) (fun i => finite h (hm i) (hs i) q)

end JetCohomology
end ANNS.ChapterIV.SteinLimit
