module

public import ANNS.ChapterIII.ExponentialGluing

/-! # ANNS III.2.137. The exponential takes sums to products even over nonreduced spaces -/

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

theorem add_domain {x : D} (z t : LocalRing (model D) x) :
    ∃ w v, Graph z w ∧ Graph t v ∧ Graph (z+t) (w*v) := by
  let S := model D
  obtain ⟨U,hu,s,rfl⟩ := S.space.presheaf.exists_germ_eq (x:=x) z
  obtain ⟨V,hv,u,rfl⟩ := S.space.presheaf.exists_germ_eq (x:=x) t
  let W : Opens S.space := U ⊓ V
  let p : W := ⟨x,hu,hv⟩
  let a := S.space.presheaf.map (homOfLE (show W ≤ U from inf_le_left)).op s
  let b := S.space.presheaf.map (homOfLE (show W ≤ V from inf_le_right)).op u
  have ha : germAt S p.property a = S.space.presheaf.germ U x hu s :=
    germAt_res inf_le_left p.property _
  have hb : germAt S p.property b = S.space.presheaf.germ V x hv u :=
    germAt_res inf_le_right p.property _
  obtain ⟨c,hc⟩ := on_domain (D:=D) (U:=W) a
  obtain ⟨d,hd⟩ := on_domain (D:=D) (U:=W) b
  have hg : On S (a+b) (c*d) := by
    apply graph_smooth (Atlas.domain D).modeled
    intro y
    have hc' : S.value y c = e0 (S.value y a) := (hc y).value
    have hd' : S.value y d = e0 (S.value y b) := (hd y).value
    change S.value y _ = e0 (S.value y _)
    rw [map_mul,map_add,hc',hd']
    exact congrArg Units.val (ANNS.LineClass.exp_add _ _).symm
  refine ⟨_,_,(congrArg (fun r => Graph r (germAt S p.property c)) ha).mp (hc p),
    (congrArg (fun r => Graph r (germAt S p.property d)) hb).mp (hd p),?_⟩
  have hh := hg p
  rw [map_add,map_mul,ha,hb] at hh
  exact hh

theorem add_germs (h : IsComplexSpace R) (p : R.space) :
    ∀ (z t : LocalRing R p), ∃ w v, Graph z w ∧ Graph t v ∧ Graph (z+t) (w*v) := by
  let P := h.patch p
  rw [← P.atCenter]
  intro z t
  let e := openStalk P.i P.center
  let j := P.ideal.inclusionMap
  have hs : Surjective (localMap j P.center) := P.ideal.germRestrict_surjective P.center
  obtain ⟨a,ha⟩ := hs (e z)
  obtain ⟨b,hb⟩ := hs (e t)
  obtain ⟨c,d,hc,hd,hcd⟩ := add_domain (D:=P.domain) (x:=P.center.val) a b
  let f := e.symm.toRingHom.comp (localMap j P.center)
  have hf {a b} (k : Graph a b) : Graph (f a) (f b) := by
    apply Graph.openImage P.i P.center
    change Graph (e (e.symm _)) (e (e.symm _))
    rw [e.apply_symm_apply,e.apply_symm_apply]
    exact k.pull j P.center
  have h1 : f a = z := e.symm_apply_eq.mpr ha
  have h2 : f b = t := e.symm_apply_eq.mpr hb
  have u := hf hc
  have v := hf hd
  have r := hf hcd
  rw [h1] at u
  rw [h2] at v
  rw [map_add,map_mul,h1,h2] at r
  exact ⟨_,_,u,v,r⟩

theorem exp_add (h : IsComplexSpace R) (s t : Sections R.space U) :
    exp h (s+t) = exp h s * exp h t := by
  apply (on_exp h _).unique h
  intro y
  let _ := h.noetherian y.val
  obtain ⟨u,v,hu,hv,hw⟩ := add_germs h y.val (germAt R y.property s) (germAt R y.property t)
  rw [map_add,map_mul,← hu.unique (on_exp h s y),← hv.unique (on_exp h t y)]
  exact hw

end Picard

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
