module

public import Oka.RelativeExtension

/-! Compatible section pairs lift uniquely through the middle term of the short exact sequence. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Relative
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Cartan Resolution
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {U V W : Opens X} {C : ShortComplex (SheafOfModules.{0} R)}
variable {J : InjectiveResolution C.X₁}


variable (e : Extension C J)

theorem Extension.correct (u : Sec C.X₂ U) (t : Sec (term J 0) U)
    (he : action e.right U (action C.g U u) = action (proj J 0) U t) :
    ∃ v : Sec C.X₂ U, action C.g U v = action C.g U u ∧ action e.left U v = t := by
  have hx : action (proj J 0) U (action e.left U u - t) = 0 := by
    rw [map_sub,action_comp,← e.target,← action_comp,he,sub_self]
  obtain ⟨a,ha⟩ := Cech.inc_lift J 0 _ hx
  let b : Sec C.X₁ U := a
  have hb : action (J.ι.f 0) U b = action e.left U u - t := ha
  refine ⟨u - action C.f U b,?_,?_⟩
  · rw [map_sub,action_null C.zero,sub_zero]
  · rw [map_sub,action_comp,e.source]
    exact (congrArg (action e.left U u - ·) hb).trans (sub_sub_cancel _ _)

theorem Extension.lift_pair (h : C.ShortExact) (s : Sec C.X₃ U) (t : Sec (term J 0) U)
    (he : action e.right U s = action (proj J 0) U t) :
    ∃ v : Sec C.X₂ U, action C.g U v = s ∧ action e.left U v = t := by
  choose D i hd u hu using fun x : U => epi_lifts C.g h.epi_g U s x x.property
  have loc (x : U) : ∃ v : Sec C.X₂ (D x),
      action C.g _ v = rst _ (i x) s ∧ action e.left _ v = rst _ (i x) t := by
    have ht : action e.right _ (action C.g _ (u x)) = action (proj J 0) _ (rst _ (i x) t) := by
      rw [hu,action_res,he,action_res]
    obtain ⟨v,hv,hv'⟩ := e.correct _ _ ht
    exact ⟨v,hv.trans (hu x),hv'⟩
  choose v hv hv' using loc
  have cov : ∀ x ∈ U, ∃ i, x ∈ D i := fun x hx => ⟨⟨x,hx⟩,hd _⟩
  have eq (x y : U) (V : Opens X) (k : V ≤ D x) (l : V ≤ D y) :
      rst _ k (v x) = rst _ l (v y) := by
    apply e.unique h
    · rw [action_res,action_res,hv,hv,rst_rst,rst_rst]
    · rw [action_res,action_res,hv',hv',rst_rst,rst_rst]
  obtain ⟨z,hz⟩ := rr_glue (under C.X₂) D i cov v eq
  change ∀ x, rst C.X₂ (i x) z = v x at hz
  refine ⟨z,local_eq _ i cov _ _ (fun x => ?_),local_eq _ i cov _ _ (fun x => ?_)⟩
  · rw [← action_res,hz,hv]
  · rw [← action_res,hz,hv']

theorem Extension.boundary_iff (h : C.ShortExact) (s : Sec C.X₃ U) :
    Cech.Boundary J 1 (action e.right U s) ↔ ∃ v, action C.g U v = s := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨v,hv,_⟩ := e.lift_pair h s t ht.symm
    exact ⟨v,hv⟩
  · rintro ⟨v,rfl⟩
    exact ⟨action e.left U v,by rw [action_comp,action_comp,e.target]⟩

end Oka.Grauert.Relative
