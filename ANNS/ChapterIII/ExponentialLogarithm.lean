module

public import ANNS.ChapterIII.ExponentialKernel
public import ANNS.ChapterIII.LogNormBranch

/-! # ANNS III.2.137. Lifting analytic logarithms to every stalk -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Picard
open ANNS.LineClass (Exp period period_ne)
open Function
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4600
set_option maxHeartbeats 1800000

open Pluriharmonic.Punctured (branch branch_analytic branch_exp open_domain domain)

theorem log_domain {x : D} {U : Opens D} (s : (Atlas.domain D).Ring U)
    (hx : x ∈ U) (hs : s.val ⟨x,hx⟩ ≠ 0) :
    ∃ u, Graph u (germAt (model D) hx s) := by
  let f := Atlas.extend s
  have hf : f x ∈ domain := fun he => hs ((Atlas.extend_eq s ⟨x,hx⟩).symm.trans he)
  have hb := (branch_analytic hf).eventually_analyticAt.and (open_domain.mem_nhds hf)
  have he := (Atlas.extend_good s hx).continuousAt.eventually hb
  obtain ⟨V,hv,ho,hm⟩ := mem_nhds_iff.mp (he.and (U.isOpen.mem_nhds hx))
  let W : Opens D := ⟨V,ho⟩
  let j : W ≤ U := fun _ hz => (hv hz).2
  let t := (Atlas.domain D).ofGood W (fun y => branch (f x) (f y) / period) (by
    intro y hy
    have ha : AnalyticAt ℂ (branch (f x)) ((Atlas.extend s ∘
        ((Atlas.domain D).chart y).e.symm) (((Atlas.domain D).chart y).e y)) := by
      rw [comp_apply,((Atlas.domain D).chart y).e.left_inv ((Atlas.domain D).mem y)]
      exact (hv hy).1.1
    exact (ha.comp (show AnalyticAt ℂ
      (Atlas.extend s ∘ ((Atlas.domain D).chart y).e.symm)
        (((Atlas.domain D).chart y).e y) from Atlas.extend_good s (j hy))).div_const)
  let r := (model D).space.presheaf.map (homOfLE j).op s
  have hr (v : W) : (model D).value v r = e0 ((model D).value v t) := by
    have h1 : (model D).value v r = f v.val :=
      ((model D).value_res j s v).trans ((Atlas.value s ⟨v.val,j v.property⟩).trans
        (Atlas.extend_eq s ⟨v.val,j v.property⟩).symm)
    rw [h1,Atlas.value]
    change f v.val = Complex.exp (branch (f x) (f v.val) / period * period)
    rw [div_mul_cancel₀ _ period_ne]
    exact (branch_exp hf (hv v.property).1.2).symm
  have g := graph_smooth (Atlas.domain D).modeled t r hr ⟨x,hm⟩
  exact ⟨_,(congrArg (Graph (R:=model D) (x:=x) (germAt (model D) (U:=W) hm t))
    (germAt_res j hm s)).mp g⟩

theorem log_stalk (h : IsComplexSpace R) (p : R.space) :
    ∀ z : LocalRing R p, IsUnit z → ∃ u, Graph u z := by
  let P := h.patch p
  rw [← P.atCenter]
  intro z hz
  let e := openStalk P.i P.center
  let j := P.ideal.inclusionMap
  have hs : Surjective (localMap j P.center) := P.ideal.germRestrict_surjective P.center
  obtain ⟨a,ha⟩ := hs (e z)
  let _ : IsLocalHom (localMap j P.center) := j.val.prop P.center
  have hu : IsUnit a := isUnit_of_map_unit (localMap j P.center) _ (ha.symm ▸ hz.map e)
  let S := model P.domain
  obtain ⟨U,hx,s,hs⟩ := S.space.presheaf.exists_germ_eq (x:=P.center.val) a
  have hn : S.germValue P.center.val a ≠ 0 := (hu.map _).ne_zero
  rw [← hs] at hn
  obtain ⟨u,hg⟩ := log_domain (D:=P.domain) (U:=U) (x:=P.center.val) s hx
    (fun h0 => hn ((Atlas.value _ ⟨_,hx⟩).trans h0))
  refine ⟨e.symm (localMap j P.center u),Graph.openImage P.i P.center ?_⟩
  change Graph (e (e.symm _)) (e z)
  rw [e.apply_symm_apply,← ha,← hs]
  exact hg.pull j P.center

end Picard

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
