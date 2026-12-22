module

public import ANNSUedaBridge.AmbientUnits
public import ANNSUedaBridge.TracePointwise

/-! # ANNS IV.6.9. Equality of analytic germs is local. -/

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
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open Topology ANNS.ChapterIV.GermCohomology
open ANNS.ChapterIV.GermCohomology.Realization
namespace AnalyticGerm
variable {D W : Opens X} {U : Opens C}

theorem same_raw {D W : Set X} {ho : IsOpen D} {hw : IsOpen W} {f g : X → ℂ}
    {hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f D}
    {hg : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ g W} {x : X} {hd : x ∈ D} {hp : x ∈ W}
    (h : Main.scalarPointGerm D ho f hf x hd = Main.scalarPointGerm W hw g hg x hp) :
    f =ᶠ[𝓝 x] g := by
  have he : f =ᶠ[𝓝ˢ ({x} : Set X)] g := Filter.Germ.coe_eq.mp (congrArg Subtype.val h)
  rwa [nhdsSet_singleton] at he

theorem eq_raw {D W : Set X} {ho : IsOpen D} {hw : IsOpen W} {f g : X → ℂ}
    {hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f D}
    {hg : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ g W} {x : X} {hd : x ∈ D} {hp : x ∈ W}
    (h : f =ᶠ[𝓝 x] g) :
    Main.scalarPointGerm D ho f hf x hd = Main.scalarPointGerm W hw g hg x hp := by
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  rwa [nhdsSet_singleton]

theorem separated {a : ∀ p : D, Stalk p.val} {b : ∀ p : W, Stalk p.val}
    (ha : Regular id a) (hb : Regular id b) {x : X} {hx : x ∈ D} {hy : x ∈ W}
    (e : a ⟨x,hx⟩ = b ⟨x,hy⟩) :
    ∀ᶠ y in 𝓝 x, ∀ (i : y ∈ D) (j : y ∈ W), a ⟨y,i⟩ = b ⟨y,j⟩ := by
  obtain ⟨S,hs,hx',f,hf,hg⟩ := ha ⟨x,hx⟩
  obtain ⟨T,ht,hy',u,hu,hv⟩ := hb ⟨x,hy⟩
  have he : f =ᶠ[𝓝 x] u :=
    same_raw ((hg _ hx').symm.trans (e.trans (hv _ hy')))
  filter_upwards [hs.mem_nhds (show x ∈ S from hx'),ht.mem_nhds (show x ∈ T from hy'),
    eventually_eventually_nhds.mpr he] with y i j h
  exact fun k l => (hg ⟨y,k⟩ i).trans ((eq_raw h).trans (hv ⟨y,l⟩ j).symm)

theorem restrict {a : ∀ p : D,Stalk p.val} (ha : Regular id a) (C : Set X) :
    Regular (Subtype.val : C → X) (U := cut C D)
      (fun p => a ⟨p.val.val,p.property⟩) := by
  intro p
  obtain ⟨T,ht,hp,f,hf,he⟩ := ha ⟨p.val.val,p.property⟩
  exact ⟨T,ht,hp,f,hf,fun q => he ⟨q.val.val,q.property⟩⟩

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] [ChartedSpace (ℂ × ℂ) X] in
theorem replaceDomain (p : U) {T : Set X} (ht : IsOpen T) (hp : p.val.val ∈ T) :
    ∃ D : Opens X, p.val.val ∈ D ∧ cut C D ≤ U ∧ (D : Set X) ⊆ T := by
  obtain ⟨S,hs,h⟩ := (IsInducing.subtypeVal (t := C)).isOpen_iff.mp U.isOpen
  have i : p.val ∈ Subtype.val ⁻¹' S := h.symm ▸ p.property
  refine ⟨⟨S ∩ T,hs.inter ht⟩,⟨i,hp⟩,?_,inter_subset_right⟩
  intro q hq
  exact show q ∈ (U : Set C) from h ▸ (show q ∈ Subtype.val ⁻¹' S from hq.1)

end AnalyticGerm

end
end ANNS.ChapterIV.SmoothCurve
