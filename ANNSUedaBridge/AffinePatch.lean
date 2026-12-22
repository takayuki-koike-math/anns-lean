module

public import ANNSUedaBridge.AffineSection

/-! # ANNS V.4.10. Local anti-holomorphic origins and propagation of holomorphicity. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

open Cartan.Boundary

variable {D : Bundle A B J} {i j : J} {x : X} {y : Y}
namespace Gauge
variable (p : Gauge D)

structure Patch (p : Gauge D) where
  i : J
  V : Opens X
  inside : V ≤ D.U i
  conn : _root_.IsConnected (V : Set X)
  g : X → ℂ
  f : X → ℂ
  lift : ∀ z ∈ V, A.Good g z
  good : ∀ z ∈ V, A.Good f z
  split : ∀ z ∈ V, p.h i z = g z + conj (f z)

theorem patches (x : X) : ∃ P : Patch p, x ∈ P.V := by
  obtain ⟨i,hi⟩ := D.covers x
  obtain ⟨W,hx,ho,hc,hk,g,f,hg,hf,he⟩ := p.prim.split_near i hi
  refine ⟨⟨i,⟨W,ho⟩,hk,hc,g,fun z => conj (f z),hg,hf,?_⟩,hx⟩
  intro z hz
  rw [starRingEnd_self_apply]
  exact he hz


variable {p : Gauge D}
namespace Patch
variable (P : Patch p)

theorem center_iff (hx : x ∈ P.V) :
    A.RegularAt B p.center x ↔ (∀ᶠ z in 𝓝 x, P.f z = P.f x) := by
  rw [p.section_at (P.inside hx)]
  constructor
  · intro h
    have ha : A.AntiholomorphicAt P.f x := by
      apply (h.subtract (P.lift x hx)).congr
      filter_upwards [P.V.isOpen.mem_nhds hx] with t ht
      change p.h _ t - _ = _
      rw [P.split t ht,add_sub_cancel_left]
    exact (P.good x hx).constant_near ha
  intro h
  apply ((P.lift x hx).add (show A.Good (fun _ => conj (P.f x)) x from analyticAt_const)).congr
  filter_upwards [P.V.isOpen.mem_nhds hx,h] with z hz he
  simp only [P.split z hz,he,Pi.add_apply]

theorem propagate (hx : x ∈ P.V) (h : A.RegularAt B p.center x) :
    ∀ z ∈ P.V, A.RegularAt B p.center z := by
  have he : EqOn P.f (fun _ => P.f x) P.V :=
    Concavity.identity P.good (fun _ _ => analyticAt_const) P.conn.isPreconnected hx
      ((P.center_iff hx).mp h)
  intro z hz
  apply (P.center_iff hz).mpr
  filter_upwards [P.V.isOpen.mem_nhds hz] with t ht using (he ht).trans (he hz).symm

end Patch

theorem section_of_germ [PreconnectedSpace X] (h : A.RegularAt B p.center x) :
    D.HasSection := by
  let S := {t | A.RegularAt B p.center t}
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun _ ht =>
    RegularAt.near ht p.continuous_center
  have e : univ ⊆ S := by
    refine isPreconnected_univ.subset_of_closure_inter_subset ho ⟨x,trivial,h⟩ ?_
    rintro y ⟨hy,_⟩
    obtain ⟨P,hP⟩ := p.patches y
    obtain ⟨t,ht,hv⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually
      (P.V.isOpen.mem_nhds hP)).exists
    exact P.propagate hv ht y hP
  exact ⟨p.center,fun t => e (mem_univ t),p.proj⟩

theorem Patch.active [PreconnectedSpace X] (P : Patch p) (hn : ¬ D.HasSection)
    (hx : x ∈ P.V) : ¬ ∀ᶠ t in 𝓝 x, P.f t = P.f x :=
  fun h => hn (p.section_of_germ ((P.center_iff hx).mpr h))

end Gauge

end
end ANNS.ChapterV.Affine
