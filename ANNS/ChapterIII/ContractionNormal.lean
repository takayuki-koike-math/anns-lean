module

public import Oka.NormalizeNonzeroCriterion
public import Oka.NormalizeNormalDomain
public import Oka.NormalizeNormalDescent
public import Oka.NormalizeModificationNormal
public import Oka.LerayModification

/-! # ANNS III.2.183. Descent of normality, including compact connected components -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction

open Set Filter
open Oka Oka.Stein Oka.Grauert Oka.Transfer Oka.Grauert.Normalize
open scoped Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {E : Set X}

/-- On a normal space the interior of an analytic set is a union of components. -/
theorem clopen_interior (a : Atlas A) (n : Normalize.Normal A) (e : AnalyticSubset A E) :
    IsClopen (interior E) := by
  refine ⟨isClosed_of_closure_subset ?_, isOpen_interior⟩
  intro p hp
  let := NormalAt.domain (A := A) (p := p) (n p) a
  obtain ⟨U,hpU,k,v,l⟩ := e p
  have hz (i : Fin k) : StalkRing.germ A.R hpU (v i) = 0 := by
    by_contra t
    have h := (nonzero_criterion a hpU (v i)).mp (mem_nonZeroDivisors_iff_ne_zero.mpr t)
    obtain ⟨x,hx,hc,hU⟩ := ((mem_closure_iff_frequently.mp hp).and_eventually
      (h.and (U.isOpen.mem_nhds hpU))).exists
    apply mem_closure_iff_frequently.mp hc
    filter_upwards [mem_interior_iff_mem_nhds.mp hx,U.isOpen.mem_nhds hU] with y hy hyU
    exact fun d => d ((sectionFn_apply (v i) hyU).trans ((l ⟨y,hyU⟩).mp hy i))
  have hv := Filter.eventually_all.mpr fun i => (germ_zero_iff hpU (v i)).mp (hz i)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [U.isOpen.mem_nhds hpU,hv] with y hy t
  exact (l ⟨y,hy⟩).mpr fun i => (sectionFn_apply (v i) hy).symm.trans (t i)

/-- A proper quotient with connected fibres cannot send an open component
    upstairs into a nowhere dense analytic subset downstairs. -/
theorem dense_above {j : TopCat.of X ⟶ TopCat.of Y} (g : Grauert.Map A B j)
    (a : Atlas A) (n : Normalize.Normal A) (c : IsClosedMap j)
    (s : Function.Surjective j) (w : ∀ y, IsConnected (Fiber j y))
    {D : Set Y} (e : AnalyticSubset B D) (d : Dense Dᶜ) : Dense (j ⁻¹' Dᶜ) := by
  let V := interior (j ⁻¹' D)
  have t : IsClopen V := clopen_interior a n (analytic_preimage g e)
  apply dense_iff_inter_open.mpr
  rintro U o ⟨p,hp⟩
  by_contra u
  have i : U ⊆ V := interior_maximal (fun x hx => Classical.byContradiction
    fun r => u ⟨x,hx,r⟩) o
  have m : Fiber j (j p) ⊆ V := (w (j p)).2.subset_isClopen t ⟨p,rfl,i hp⟩
  have l : j p ∈ (j '' Vᶜ)ᶜ := by
    rintro ⟨x,hx,h⟩
    exact hx (m h)
  obtain ⟨y,hy,f⟩ := dense_iff_inter_open.mp d _ (c _ t.2.isClosed_compl).isOpen_compl ⟨j p,l⟩
  obtain ⟨x,rfl⟩ := s y
  exact f (interior_subset (s := j ⁻¹' D) (show x ∈ V from Classical.byContradiction fun r => hy ⟨x,r,rfl⟩))

theorem normal_target [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    {j : TopCat.of X ⟶ TopCat.of Y} (g : Grauert.Map A B j)
    (a : Atlas A) (b : Atlas B) (n : Normalize.Normal A) (c : IsClosedMap j)
    (s : Function.Surjective j) (w : ∀ y, IsConnected (Fiber j y))
    (i : IsIso g.ringMap) : Normalize.Normal B := by
  have d := dense_above g a n c s w (Normalize.exceptional_analytic b) (dense_normal b)
  exact fun p => ((structure_iso_iff g s c).mp i p).normal b a d n s

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction


