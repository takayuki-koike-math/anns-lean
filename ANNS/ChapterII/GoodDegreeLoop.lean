module

public import ANNS.ChapterII.GoodDegreeRefinement

/-! # ANNS II.3.85. The loop formula on the original cover -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Simplicial

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne

open Comparison ANNS.Integral ANNS.SmallSingular
open ANNS.Integral.SmallSingular

universe u

variable {X : TopCat.{u}} {ι : Type u} {U : ι → Opens X}
    {G : Type u} [AddCommGroup G]

open ANNS.AlgebraicTopology unitInterval

open scoped Classical
open Coordinates

variable {κ : Type u} {V : κ → Opens X}

theorem loop_formula (hu : iSup U = ⊤) (h : Good U) (hv : iSup V = ⊤)
    (a : A (GX X G) V 1) (ha : d (GX X G) V 1 a = 0) (c : SingularCycles X G)
    (e : singularToSheaf hu h G 1 (singularClass c) = kappa (GX X G) 1 hv (cl a ha))
    {x : X} (r : κ) (hr : x ∈ V r) (γ : Path x x) :
    ∃ (n : ℕ) (t : ℕ → I) (j : ℕ → κ),
      t 0 = 0 ∧ t (n+1) = 1 ∧ j 0 = r ∧ j n = r ∧
      (∀ k ≤ n, t k ≤ t (k+1)) ∧
      (∀ k ≤ n, Set.MapsTo γ (Set.Icc (t k) (t (k+1))) (V (j k))) ∧
      c.val (pathSimplex γ) = ∑ k ∈ Finset.range n, entry a (j k) (j (k+1)) (γ (t (k+1))) := by
  obtain ⟨v,hv',hp⟩ := refined_potentials hu h hv a ha c e
  obtain ⟨i,hi⟩ := covers hu x
  let W := grid U V
  have hw (y : X) : ∃ k, y ∈ sets W k := by
    obtain ⟨l,hl⟩ := covers hu y
    obtain ⟨s,hs⟩ := covers hv y
    exact ⟨(l,s),hl,hs⟩
  obtain ⟨n,t,j,_,h₀,h₁,ht,hj,hj',hs,hs'⟩ :=
    ANNS.PathSubdivision.loop_subdivision (sets W) (fun k ↦ (W k).isOpen) hw (i,r) ⟨hi,hr⟩ γ
  have H (k) (hk : k ≤ n) : Set.MapsTo γ (Set.Icc (t k) (t (k+1))) (W (j k)) := by
    rcases hk.eq_or_lt with rfl | hl
    · exact hs'
    · exact fun z hz ↦ hs k hl ⟨hz.1,hz.2.trans (ht (k+1) hl).le⟩
  refine ⟨n,t,fun k ↦ (j k).2,h₀,h₁,congrArg Prod.snd hj,congrArg Prod.snd hj',
    fun k hk ↦ (ht k hk).le,fun k hk z hz ↦ (H k hk hz).2,?_⟩
  have E := telescope γ c _ t j v hv' hp n (fun k hk ↦ (ht k hk).le) H
  rw [h₀,h₁,Path.subpath_zero_one,
    show pathSimplex (γ.cast γ.source γ.target) = pathSimplex γ from rfl,
    γ.source,γ.target,hj,hj',sub_self,zero_add] at E
  refine E.trans (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hk' := Finset.mem_range.mp hk
  exact entry_pull a (cols U V) (j k) (j (k+1)) _
    (H k hk'.le ⟨(ht k hk'.le).le,le_rfl⟩) (H (k+1) hk' ⟨le_rfl,(ht _ hk').le⟩)

end ANNS.ChapterII.OrderedCech.TopologicalComparison.DegreeOne
