module

public import ANNSUedaBridge.JetSolutions

/-! # ANNS IV.2.27. Simultaneous holomorphic representatives on a finite basic refinement. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Functions
namespace Panels
open ANNS.ChapterII.OrderedCech
variable {J : Type} {Ω : Set X}

variable (D : Panels C)

def Represents (n : ℕ) (b : ∀ i,(jets C n).group (D.trace i))
    (a : D.Key) (f : space (D.basic a)) : Prop :=
  ∀ (p : C) (h : p.val ∈ D.basic a),
    projection n p (stalk f p.val h) = (b a.1).val ⟨p,D.basic_le a h⟩

theorem inside (A : Cover C J Ω) (b : ∀ i,(jets C n).group (D.trace i)) (p : C) :
    ∃ a : D.Key,p.val ∈ D.basic a ∧
      (∃ j,(D.basic a : Set X) ⊆ A.domain j) ∧ ∃ f,D.Represents n b a f := by
  obtain ⟨i,hi⟩ := D.covers p p.property
  obtain ⟨j,hj⟩ := mem_iUnion.mp (A.covers p.property)
  let t : Line.InfinitesimalLayer.S (D.trace i) n := ⟨(b i).val,(b i).property⟩
  obtain ⟨r⟩ := t.exists_nearRepresentative ⟨p,hi⟩
  obtain ⟨e,hp,he⟩ := D.basic_inside ((A.isOpen j).inter r.isOpen) ⟨hj,r.point_mem⟩ hi
  let a : D.Key := ⟨i,e⟩
  have hs : (D.basic a : Set X) ⊆ r.domain := he.trans inter_subset_right
  let f := ofFunction (D.basic a) r.func (r.holomorphic.mono hs)
  refine ⟨a,hp,⟨j,he.trans inter_subset_left⟩,f,?_⟩
  intro q hq
  have eq : stalk f q.val hq =
      Main.scalarPointGerm _ r.isOpen r.func r.holomorphic q.val (hs hq) := by
    apply eq_raw
    filter_upwards [(D.basic a).isOpen.mem_nhds hq] with y hy
    exact value f hy
  rw [eq]
  exact r.represents q.val ⟨q.property,hs hq⟩

theorem simultaneous (A : Cover C J Ω) (hc : IsCompact C)
    (b : ∀ i,(jets C n).group (D.trace i)) :
    ∃ S : D.Selection A,∃ f : S.Vertices,∀ a : S.val,D.Represents n b a.val (f a) := by
  classical
  obtain ⟨s,hs,he⟩ := D.finite_subfamily hc
    (fun a => (∃ j,(D.basic a : Set X) ⊆ A.domain j) ∧ ∃ f,D.Represents n b a f)
    (fun x hx => D.inside A b ⟨x,hx⟩)
  exact ⟨⟨s,fun a ha => (hs a ha).1,he⟩,fun a => (hs a.val a.property).2.choose,
    fun a => (hs a.val a.property).2.choose_spec⟩

end Panels

end
end ANNS.ChapterIV.JetTopology
