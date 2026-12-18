module

public import Oka.AnalyticSpacePointIdeal
public import Oka.TraceChangePoint
public import Oka.ClosedSupportUnit

/-! Over the reduced one-point space the canonical closed coefficient quotient is an isomorphism in every degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan
variable {W X Y Z : AnalyticSpace}

namespace BaseChange
open IdealFamily

theorem point_ideal_zero (p z : pt) : Components.along pt.T {p} z = ⊥ := by
  have e := Subsingleton.elim z p
  subst z
  rw [along_point]
  refine eq_bot_iff.mpr ?_
  intro x h
  change x = 0
  have a : pt.residue p x = 0 := (mem_maximal pt.T x).mp h
  rw [← pt_scalar_residue p x,a,map_zero]

theorem point_quotient (g : W ⟶ pt) (p : pt) (N : SheafOfModules.{0} W.R) :
    IsIso (toClosed g.lift W.scalars {p} N) := by
  have a : IdealFamily.Kills W.scalars (IdealFamily.pulled g.lift (Components.along pt.T {p})) (𝟙 N) := by
    intro x y hy
    let _ := StalkModule.structureAt W.scalars N x
    rw [IdealFamily.part,IdealFamily.pulled,point_ideal_zero,Ideal.map_bot,Submodule.bot_smul,Submodule.mem_bot] at hy
    rw [hy,map_zero]
  let t := IdealFamily.desc W.scalars (𝟙 N) a
  have w : toClosed g.lift W.scalars {p} N ≫ t = 𝟙 N :=
    IdealFamily.commutes _ _ a
  exact ⟨⟨t,w,(cancel_epi (toClosed g.lift W.scalars {p} N)).mp
    (by rw [← Category.assoc,w,Category.id_comp,Category.comp_id])⟩⟩

theorem point_specialize (g : W ⟶ pt) (q : ℕ) (p : pt) (N : SheafOfModules.{0} W.R) :
    Function.Bijective (TraceChange.specialize g.lift q p W.scalars N) := by
  let _ := point_quotient g p N
  let a := ProperBase.traceMap g.base p (toClosed g.lift W.scalars {p} N)
  have : IsIso a := by
    unfold a ProperBase.traceMap CompactTrace.map
    infer_instance
  exact (ClosedSupport.isoH (asIso a) q).bijective
end BaseChange
end Oka.Grauert.AnalyticSpace
