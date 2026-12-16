module

public import Oka.ConvexCompact

/-! Every noncompact closed set contains a closed discrete subset carrying an unbounded function. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

variable [T1Space X]

theorem closed_discrete (h : ∀ p : X, ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ (V ∩ K).Finite) :
    IsClosed K ∧ _root_.IsDiscrete K := by
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨V,hV,i,d⟩ := h p
    have a : p ∈ (V ∩ K)ᶜ := fun e => hp e.2
    exact mem_of_superset (inter_mem (hV.mem_nhds i) (d.isClosed.isOpen_compl.mem_nhds a))
      (fun _ hx e => hx.2 ⟨hx.1,e⟩)
  · apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro p hp
    obtain ⟨V,hV,i,d⟩ := h p
    refine ⟨V ∩ ((V ∩ K) \ {p})ᶜ,hV.inter d.sdiff.isClosed.isOpen_compl,?_⟩
    ext x
    constructor
    · exact fun e => Classical.byContradiction fun hn => e.1.2 ⟨⟨e.1.1,e.2⟩,hn⟩
    · rintro rfl
      exact ⟨⟨i,fun e => e.2 rfl⟩,hp⟩

variable [LocallyCompactSpace X] [SigmaCompactSpace X]

theorem unbounded_on (hK : IsClosed K) (h : ¬IsCompact K) :
    ∃ (D : Set X) (_ : D ⊆ K) (_ : IsClosed D) (_ : _root_.IsDiscrete D) (g : D → ℂ),
      ∀ r : ℝ, ∃ y : D, r < ‖g y‖ := by
  let E := CompactExhaustion.choice X
  have hm : Monotone (fun n => (E n : Set X)) := monotone_nat_of_le_succ E.subset_succ
  choose t ht he using fun n => not_subset.mp (show ¬K ⊆ E n from fun e =>
    h ((E.isCompact n).of_isClosed_subset hK e))
  have d : IsClosed (range t) ∧ _root_.IsDiscrete (range t) := by
    apply closed_discrete
    intro p
    obtain ⟨n,hn⟩ := E.exists_mem p
    refine ⟨interior (E (n+1)),isOpen_interior,E.subset_interior_succ n hn,?_⟩
    apply ((Finset.range (n+1)).finite_toSet.image t).subset
    rintro _ ⟨hx,m,rfl⟩
    exact ⟨m,Finset.mem_range.mpr (lt_of_not_ge fun hle => he m
      (hm hle (interior_subset hx))),rfl⟩
  refine ⟨range t,by rintro _ ⟨n,rfl⟩; exact ht n,d.1,d.2,
    fun y => (Nat.find (E.exists_mem y.val) : ℂ),?_⟩
  intro r
  obtain ⟨n,hn⟩ := exists_nat_gt r
  refine ⟨⟨t n,mem_range_self n⟩,?_⟩
  have e : n < Nat.find (E.exists_mem (t n)) :=
    lt_of_not_ge fun hle => he n (hm hle (Nat.find_spec (E.exists_mem (t n))))
  rw [Complex.norm_natCast]
  exact hn.trans (Nat.cast_lt.mpr e)
end Oka.Grauert.Convexity
