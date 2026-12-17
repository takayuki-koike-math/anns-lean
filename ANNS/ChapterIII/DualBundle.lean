module

public import ANNS.ChapterIII.DualCoefficients
public import ANNS.ChapterIII.HolomorphicNative

/-! # ANNS III.2.12–14. The holomorphic dual and its inverse-transpose rule. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open BundleSections RankDescent ANNS.ChapterII.Ringed.Descent.Frame

namespace Dual

variable {i j : P.I}

theorem change (hi : x ∈ P.U i) (hj : x ∈ P.U j) (a : H r →L[ℂ] ℂ) :
    express P j x (restore P i x a) = a.comp (P.changeL j i x) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [express_apply,restore_apply,ContinuousLinearMap.comp_apply,P.changeL_apply hj hi]

theorem change_good (hi : x ∈ P.U i) (hj : x ∈ P.U j) (a : H r →L[ℂ] ℂ) :
    A.Good (fun z ↦ express P j z (restore P i z a)) x := by
  apply ((good_const a).clm_comp (P.changeL_good hj hi)).congr
  filter_upwards [(P.U i).isOpen.eventually_mem hi,(P.U j).isOpen.eventually_mem hj] with z h k
  exact (change P h k a).symm

def coordinates : Coordinates A (fun x ↦ Module.Dual ℂ (V x)) r where
  I := P.I
  U := P.U
  cover := P.cover
  read i x := (pack r).toLinearEquiv.toLinearMap.comp (express P i x)
  write i x := (restore P i x).comp (pack r).symm.toLinearEquiv.toLinearMap
  left i x h a := by
    change restore P i x ((pack r).symm (pack r (express P i x a))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply,left P h]
  right i x h a := by
    change pack r (express P i x (restore P i x ((pack r).symm a))) = _
    rw [right P h,ContinuousLinearEquiv.apply_symm_apply]
  good _ _ _ hi hj v := (change_good P hi hj ((pack r).symm v)).postcomp ((pack r).analyticAt _)

abbrev bundle : Object A r := (coordinates P).object

theorem pairing (hi : x ∈ P.U i) (a : Module.Dual ℂ (V x)) (v : V x) :
    (bundle P).data.read i x a ⬝ᵥ P.read i x v = a v := by
  rw [(coordinates P).read_eq (i := i) hi]
  change pack r (express P i x a) ⬝ᵥ _ = _
  rw [pack_apply,express_apply,P.write_read hi]

theorem good_iff (hi : x ∈ P.U i) (a : ∀ x, Module.Dual ℂ (V x)) :
    (bundle P).data.Good a x ↔ A.Good (fun z ↦ express P i z (a z)) x := by
  refine ((coordinates P).good_iff (i := i) hi).trans ⟨fun h ↦ ?_,
    fun h ↦ h.postcomp ((pack r).analyticAt _)⟩
  exact (h.postcomp ((pack r).symm.analyticAt _)).congr
    (Eventually.of_forall fun y ↦ (pack r).symm_apply_apply (express P i y (a y)))

end Dual

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
