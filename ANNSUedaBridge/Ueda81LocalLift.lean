module

public import ANNSUedaBridge.Ueda81Generator

/-! # ANNS IV.8.1. Produce local holomorphic defining functions from quotient sections. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
set_option Elab.async false
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}

open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
variable {J K I : Type} {Ω Ψ : Set X} {m n : ℕ}
    {A : System C J Ω} {B : System C K Ψ} {ι : K → J}

namespace System

namespace FlatData

variable {D : FlatData C J}

structure Patch (s : D.DefiningJet n) (p : C) where
  j : J
  V : Set X
  op : IsOpen V
  mem : p.val ∈ V
  sub : V ⊆ D.V j
  f : X → ℂ
  hol : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f V
  zero : ∀ x, x ∈ V → (f x = 0 ↔ x ∈ C)
  represents : ∀ x (hx : x ∈ C ∩ V),
    Ideal.Quotient.mk (ideal C x ^ (n+1+1)) (Main.scalarPointGerm V op f hol x hx.2) =
      (s.image.part j).val ⟨⟨x,hx.1⟩,sub hx.2⟩

variable [T2Space X] (hs : Smooth C) (hc : IsCompact C)

include hs hc in
theorem zero_near (p : C) (U : Set X) (hu : IsOpen U) (hp : p.val ∈ U)
    (f : X → ℂ) (hf : ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ f U)
    (gen : Ideal.span {Main.scalarPointGerm U hu f hf p.val hp} = ideal C p.val) :
    ∃ W : Set X, IsOpen W ∧ p.val ∈ W ∧ W ⊆ U ∧ ∀ x ∈ W, f x = 0 → x ∈ C := by
  obtain ⟨r⟩ := Ueda.Oka.exists_centeredCurveEquation C (hs.reduced hc.isClosed) p.val p.property
  let V := U ∩ r.domain
  have hV : IsOpen V := hu.inter r.isOpen
  have hpV : p.val ∈ V := ⟨hp,r.point_mem⟩
  have h1 := hf.mono (show V ⊆ U from inter_subset_left)
  have h2 := r.holomorphic.mono (show V ⊆ r.domain from inter_subset_right)
  have hgen : Ideal.span {Main.scalarPointGerm V hV f h1 p.val hpV} = ideal C p.val := gen
  have hmem : Main.scalarPointGerm V hV r.func h2 p.val hpV ∈ ideal C p.val ^ 1 := by
    rw [pow_one]
    have e : Ideal.span {Main.scalarPointGerm V hV r.func h2 p.val hpV} =
        ideal C p.val := r.center_generates
    rw [← e]
    exact Ideal.subset_span (mem_singleton _)
  obtain ⟨W,a,hw,hm,hwv,_,e⟩ := exists_local_factor_of_center_power C V hV f r.func h1 h2
    p.val hpV hgen 1 hmem
  refine ⟨W,hw,hm,hwv.trans inter_subset_left,fun x hx he => ?_⟩
  apply (r.zero_iff x (hwv hx).2).mp
  simpa only [he,pow_one,zero_mul] using e hx

include hs hc in
theorem patch_at (s : D.DefiningJet n) (p : C) (i : J)
    (hi : p ∈ D.line.patches C i) : ∃ u : Patch s p, u.j = i := by
  obtain ⟨r⟩ := (s.image.part i).exists_nearRepresentative ⟨p,hi⟩
  have hgen := s.generates p hs hc i hi _ (r.represents p.val ⟨p.property,r.point_mem⟩)
  obtain ⟨W,hw,hm,hwv,he⟩ := zero_near hs hc p _ r.isOpen r.point_mem r.func r.holomorphic hgen
  let V := W ∩ D.V i
  have op : IsOpen V := hw.inter (D.line.isOpen i)
  have sub : V ⊆ r.domain := inter_subset_left.trans hwv
  have h := r.holomorphic.mono sub
  have rep (x : X) (hx : x ∈ C ∩ V) :
      Ideal.Quotient.mk (ideal C x ^ (n+1+1)) (Main.scalarPointGerm V op r.func h x hx.2) =
        (s.image.part i).val ⟨⟨x,hx.1⟩,hx.2.2⟩ :=
    r.represents x ⟨hx.1,sub hx.2⟩
  refine ⟨⟨i,V,op,⟨hm,hi⟩,inter_subset_right,r.func,h,?_,rep⟩,rfl⟩
  intro x hx
  refine ⟨he x hx.1,fun hxC => ?_⟩
  have e := s.generates ⟨x,hxC⟩ hs hc i hx.2 _ (rep x ⟨hxC,hx⟩)
  have g : Main.scalarPointGerm V op r.func h x hx ∈ ideal C x := by
    rw [← e]
    exact Ideal.subset_span (mem_singleton _)
  exact vanish_at ⟨x,hxC⟩ g

include hs hc in
theorem patch_exists (s : D.DefiningJet n) (p : C) : Nonempty (Patch s p) := by
  obtain ⟨i,hi⟩ := D.line.covers_patches D.cover p
  obtain ⟨u,_⟩ := patch_at hs hc s p i hi
  exact ⟨u⟩

end FlatData

end System

end
end ANNS.ChapterIV.SmoothCurve
