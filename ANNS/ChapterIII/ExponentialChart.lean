module

public import ANNS.ChapterIII.ExponentialTransport

/-! # ANNS III.2.137. Local representatives of the exponential in any quotient chart -/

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

def On (R : LocRingSpC) {U : Opens R.space} (s t : Sections R.space U) : Prop :=
  ∀ x : U, Graph (germAt R x.property s) (germAt R x.property t)

theorem On.unique (h : IsComplexSpace R) {s t v : Sections R.space U}
    (g : On R s t) (k : On R s v) : t = v := by
  apply TopCat.Presheaf.section_ext R.space.sheaf U
  intro p hp
  let _ := h.noetherian p
  exact (g ⟨p,hp⟩).unique (k ⟨p,hp⟩)

theorem On.res {s t : Sections R.space U} (g : On R s t) (i : V ≤ U) :
    On R (R.space.presheaf.map (homOfLE i).op s)
      (R.space.presheaf.map (homOfLE i).op t) := by
  intro p
  rw [germAt_res,germAt_res]
  exact g ⟨p.val,i p.property⟩

theorem On.pull {W' : Opens T.space} {s t : Sections T.space W'} (i : R ⟶ T) (g : On T s t) :
    On R (i.val.c.app (op W') s) (i.val.c.app (op W') t) := by
  intro p
  have h := Graph.pull i p.val (g ⟨i.val.base p.val,p.property⟩)
  have he (a : Sections T.space W') :
      localMap i p.val (germAt T (x:=i.val.base p.val) (U:=W') p.property a) =
        germAt R p.property (i.val.c.app (op W') a) :=
    PresheafedSpace.stalkMap_germ_apply i.val.toHom W' p.val p.property a
  rw [← he,← he]
  exact h

theorem on_domain {U : Opens D} (s : (Atlas.domain D).Ring U) :
    ∃ t : Sections (model D).space U, On (model D) s t := by
  let t := (Atlas.domain D).ofGood U (e0 ∘ Atlas.extend s)
    (fun y hy => (e0_analytic _).comp (show AnalyticAt ℂ
      (Atlas.extend s ∘ ((Atlas.domain D).chart y).e.symm)
        (((Atlas.domain D).chart y).e y) from Atlas.extend_good s hy))
  refine ⟨t,graph_smooth (Atlas.domain D).modeled s t (fun p => ?_)⟩
  rw [Atlas.value,Atlas.value]
  change e0 (Atlas.extend s p.val) = e0 (s.val p)
  rw [Atlas.extend_eq]

theorem on_quotient (J : DefiningIdeal (model D)) {B : Opens J.object.space}
    (s : Sections J.object.space B) (p : J.base) (hp : p ∈ B) :
    ∃ (V : Opens J.object.space) (i : V ≤ B), p ∈ V ∧
      ∃ t : Sections J.object.space V, On J.object
        (J.object.space.presheaf.map (homOfLE i).op s) t := by
  obtain ⟨W,rfl⟩ := J.pre_surjective B
  obtain ⟨V,i,hv,r,hr⟩ := J.local_lifts W s p.val hp
  obtain ⟨t,ht⟩ := on_domain (D:=D) (U:=V) r
  refine ⟨J.pre V,(Opens.map J.j).monotone i,hv,J.restriction V t,?_⟩
  have he : J.restriction V r = J.object.space.presheaf.map
      (homOfLE ((Opens.map J.j).monotone i)).op s := hr
  rw [← he]
  exact On.pull J.inclusionMap ht

end Picard

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
