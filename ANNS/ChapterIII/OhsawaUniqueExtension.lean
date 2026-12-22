module

public import ANNS.ChapterIII.OhsawaEnds

/-! # ANNS III.2.192. Unique extension for the actual ring of holomorphic functions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1560000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option backward.defeqAttrib.useBackward true
open ComplexGeometry Filter Set Function
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {Ω W U : Opens X}
    {x y : X} {K C S : Set X} {f g : X → ℂ}
variable [T2Space X]

def punctured (Ω : Opens X) (k : IsCompact K) : Opens X :=
  ⟨(Ω : Set X) \ K,Ω.isOpen.sdiff k.isClosed⟩

theorem outside_point (hx : x ∈ frontier (Ω : Set X)) (k : IsCompact K) (i : K ⊆ Ω)
    {V : Set X} (o : IsOpen V) (v : x ∈ V) :
    ∃ y ∈ V, y ∈ (Ω : Set X) \ K := by
  rw [Ω.isOpen.frontier_eq] at hx
  obtain ⟨y,⟨w,q⟩,s⟩ := mem_closure_iff.mp hx.1 (V \ K) (o.sdiff k.isClosed)
    ⟨v,fun t => hx.2 (i t)⟩
  exact ⟨y,w,s,q⟩

theorem AtInfinity.extendFn (h : AtInfinity A Ω) (k : IsCompact K) (i : K ⊆ Ω)
    (nc : NoCompactComponent Ω K) (hf : ∀ y ∈ (Ω : Set X) \ K, A.Good f y) :
    ∃ g : X → ℂ, (∀ y ∈ Ω, A.Good g y) ∧ EqOn f g ((Ω : Set X) \ K) := by
  obtain ⟨g,hg,C,l,j,q⟩ := h K k i f hf
  exact ⟨g,hg,propagate k nc hf hg l j q⟩

theorem unique (t : _root_.IsPreconnected (Ω : Set X))
    (w : (frontier (Ω : Set X)).Nonempty) (k : IsCompact K) (i : K ⊆ Ω)
    (hf : ∀ y ∈ Ω, A.Good f y) (hg : ∀ y ∈ Ω, A.Good g y)
    (e : EqOn f g ((Ω : Set X) \ K)) : EqOn f g Ω := by
  obtain ⟨x,hx⟩ := w
  obtain ⟨y,_,hy⟩ := outside_point hx k i isOpen_univ (mem_univ x)
  apply Cartan.Boundary.Concavity.identity hf hg t hy.1
  filter_upwards [(Ω.isOpen.sdiff k.isClosed).mem_nhds hy] with _ hw using e hw

def Extension (A : Atlas X) (Ω : Opens X) (k : IsCompact K) : Prop :=
  ∀ s : A.Ring (punctured Ω k), ∃! u : A.Ring Ω,
    ∀ z : punctured Ω k, u.val ⟨z.val,z.property.1⟩ = s.val z

theorem AtInfinity.extension (h : AtInfinity A Ω) (t : _root_.IsPreconnected (Ω : Set X))
    (w : (frontier (Ω : Set X)).Nonempty) (k : IsCompact K) (i : K ⊆ Ω)
    (nc : NoCompactComponent Ω K) : Extension A Ω k := by
  intro s
  obtain ⟨g,hg,e⟩ := h.extendFn k i nc (f:=Atlas.extend s)
    (fun _ hy => Atlas.extend_good s hy)
  refine ⟨A.ofGood Ω g hg,fun z => (e z.property).symm.trans (Atlas.extend_eq s z),?_⟩
  intro u hu
  have v : EqOn (Atlas.extend u) g Ω := by
    apply unique t w k i (fun _ hy => Atlas.extend_good u hy) hg
    intro y hy
    exact (Atlas.extend_eq u ⟨y,hy.1⟩).trans ((hu ⟨y,hy⟩).trans
      ((Atlas.extend_eq s ⟨y,hy⟩).symm.trans (e hy)))
  apply Subtype.ext
  funext z
  exact (Atlas.extend_eq u z).symm.trans (v z.property)

end ANNS.ChapterIII.Ohsawa.Hartogs
