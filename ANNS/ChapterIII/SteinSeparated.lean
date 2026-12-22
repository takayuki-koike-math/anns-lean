module

public import Oka.SteinInside
public import Oka.ForsterSteinCriterion
public import Oka.DisjointSections

/-! # ANNS III.2.187. Stein spaces covered by finitely many pairwise disjoint Stein opens -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1370000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ProjectionCharts

open Oka Oka.Stein Oka.Transfer Oka.Grauert Set
variable {D I : Type} [TopologicalSpace D] {F : Functions D}
variable {U W : Opens D} {V : I → Opens D}

variable (c : ∀ x, ∃ i, x ∈ V i)
variable (d : ∀ i j x, x ∈ V i → x ∈ V j → i = j)
include c d

theorem clopen (i : I) : IsClosed (V i : Set D) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨j,hj⟩ := c x
  refine ⟨_,?_,(V j).isOpen,hj⟩
  intro z hz h
  exact hx ((d j i z hz h) ▸ hj)

theorem zero_extension (i : I) (s : (onOpen F (V i)).Global) :
    ∃ t : F.Global, (∀ x : V i, F.val t x.val = (onOpen F (V i)).val s x) ∧
      (∀ x ∉ V i, F.val t x = 0) := by
  let f (j : I) : Coeff F.R (V j) := if h : j = i then
    ρ F.R (show V j ≤ Open.up (V i) ⊤ by rw [h]; exact Open.up_top _) s else 0
  obtain ⟨t,e⟩ := Transfer.glue (SheafOfModules.unit F.R) (D := ⊤) (A := V)
    (fun _ => le_top) (fun x _ => c x) d f
  have b (j) (x : V j) : F.val t x.val = F.ev x (f j) :=
    (F.res le_top x t).symm.trans (congrArg (F.ev x) (e j))
  refine ⟨t,fun x => (b i x).trans ?_,fun x hx => ?_⟩
  · simp only [f,dite_eq_left rfl]
    exact F.res _ _ _
  · obtain ⟨j,hj⟩ := c x
    have n : j ≠ i := fun l => hx (l ▸ hj)
    exact (b j ⟨x,hj⟩).trans (by simp only [f,dite_eq_right n,map_zero])

variable (a : ∀ i, SteinOpen F (V i))
include a

theorem separates : Convexity.Separates F := by
  intro x y ne
  obtain ⟨i,hx⟩ := c x
  by_cases hy : y ∈ V i
  · obtain ⟨s,u⟩ := IsStein.separate (a i) ⟨x,hx⟩ ⟨y,hy⟩
      (fun e => ne (congrArg Subtype.val e))
    obtain ⟨t,f,_⟩ := zero_extension c d i s
    exact ⟨t,fun j => u ((f ⟨x,hx⟩).symm.trans (j.trans (f ⟨y,hy⟩)))⟩
  obtain ⟨t,f,g⟩ := zero_extension (F := F) c d i 1
  refine ⟨t,fun j => one_ne_zero (α := ℂ) ?_⟩
  exact (map_one ((onOpen F (V i)).ev (U := ⊤) ⟨⟨x,hx⟩,trivial⟩)).symm.trans
    ((f ⟨x,hx⟩).symm.trans (j.trans (g y hy)))

theorem convex [Finite I] (u : ∀ i, V i) : Convexity.Convex F := by
  intro L k
  let B (i) : Set (V i) := insert (u i) (Subtype.val ⁻¹' L)
  have b (i) : IsCompact (B i) :=
    (((clopen c d i).isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage k)).insert _
  let H (i) := (onOpen F (V i)).hull (B i)
  have r (i) : IsCompact (H i) := IsStein.convex (a i) _ (b i)
  apply (isCompact_iUnion (f := fun i => Subtype.val '' H i)
    (fun i => (r i).image continuous_subtypeVal)).of_isClosed_subset (F.hull_closed L)
  intro x hx
  obtain ⟨i,hi⟩ := c x
  refine mem_iUnion.mpr ⟨i,⟨x,hi⟩,?_,rfl⟩
  intro s l h
  obtain ⟨t,f,g⟩ := zero_extension c d i s
  rw [← f]
  apply hx t l
  intro y hy
  by_cases j : y ∈ V i
  · rw [f ⟨y,j⟩]
    exact h _ (Or.inr hy)
  rw [g y j,norm_zero]
  exact (norm_nonneg _).trans (h (u i) (Or.inl rfl))

theorem disjoint_stein [Finite I] [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D]
    (b : Atlas F) (u : ∀ i, V i) : IsStein F :=
  (Convexity.stein_iff b).mpr ⟨convex c d a u,separates c d a⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ProjectionCharts


