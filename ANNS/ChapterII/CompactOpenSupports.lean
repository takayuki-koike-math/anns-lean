module

public import ANNS.ChapterII.LocalCohomologyNatural
public import ANNS.ChapterII.FineConnectingFormula

/-! # ANNS II.3.74. Extension by zero and compact supports in an open subset -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SheafModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

namespace CompactMV

open MayerVietoris HomologicalComplex

variable [T2Space X] {U V W : Opens X}

def withinOpen (U : Opens X) : Supports X where
  sets := {K | IsCompact K ∧ K ⊆ U}
  nonempty := ⟨∅,isCompact_empty,Set.empty_subset _⟩
  closed h := h.1.isClosed
  union h k := ⟨h.1.union k.1,Set.union_subset h.2 k.2⟩
  smaller h he hc := ⟨h.1.of_isClosed_subset hc he,he.trans h.2⟩

theorem top_eq : withinOpen (⊤ : Opens X) = Supports.compact X := by
  unfold withinOpen Supports.compact
  congr 1
  ext s
  exact and_iff_left (fun _ _ ↦ trivial)

theorem enlarges [LocallyCompactSpace X] (U : Opens X) : (withinOpen U).Enlarges := by
  intro K h
  obtain ⟨L,hL,h₁,h₂⟩ := exists_compact_between h.1 U.isOpen h.2
  exact ⟨L,⟨hL,h₂⟩,h₁⟩

variable (F : SheafOfModules.{u} R)

abbrev CS (U : Opens X) := supported R (withinOpen U) F

def localSupport (s : Sec R F U) : Set X := {x | family R F s x ≠ 0}

omit [T2Space X] in
theorem localSupport_subset (s : Sec R F U) : localSupport R F s ⊆ U := by
  intro x hx
  by_contra hn
  exact hx (dite_eq_right (show x ∉ U from hn))

theorem extension_by_zero (s : Sec R F U) (h : IsCompact (localSupport R F s)) :
    ∃! t : CS R F U, res R F le_top t.val = s := by
  have hv (x : X) (_ : x ∈ (⊤ : Opens X)) : (rule R F).valid x (family R F s) := by
    by_cases hx : x ∈ U
    · exact valid_family R F s x hx
    have hn : x ∉ localSupport R F s := fun h ↦ hx (localSupport_subset R F s h)
    apply (rule R F).congr (valid_zero R F x)
    filter_upwards [h.isClosed.isOpen_compl.mem_nhds hn] with y hy
    exact (not_not.mp hy : family R F s y = 0).symm
  obtain ⟨t,ht⟩ := realize R F (family R F s) hv
  have hs : supp R t = localSupport R F s := by
    ext x
    exact not_congr (eq_iff_eq_cancel_right.mpr (ht x trivial))
  have hm : t ∈ CS R F U := by
    change IsCompact (supp R t) ∧ supp R t ⊆ U
    rw [hs]
    exact ⟨h,localSupport_subset R F s⟩
  refine ⟨⟨t,hm⟩,sec_ext R F (fun x hx ↦ (res_germ R F _ t hx).trans (ht x trivial)),?_⟩
  intro a ha
  apply Subtype.ext
  apply sec_ext R F
  intro x hx
  change family R F a.val x = family R F t x
  rw [ht x trivial]
  by_cases hu : x ∈ U
  · rw [← res_germ R F le_top a.val hu,ha]
  · exact (not_not.mp (fun hn ↦ hu (a.property.2 hn)) : family R F a.val x = 0).trans
      (by simp [family,hu])

theorem supported_res (t : CS R F U) :
    localSupport R F (res R F (le_top : U ≤ ⊤) t.val) = supp R t.val := by
  ext x
  by_cases hu : x ∈ U
  · simp only [localSupport,supp,Set.mem_ofPred_eq,res_germ R F _ _ hu]
  · exact iff_of_false (fun h ↦ hu (localSupport_subset R F _ h)) (fun h ↦ hu (t.property.2 h))

def restrictCompact (U : Opens X) :
    CS R F U ≃ {s : Sec R F U // IsCompact (localSupport R F s)} := by
  let r : CS R F U → {s : Sec R F U // IsCompact (localSupport R F s)} :=
    fun t ↦ ⟨res R F le_top t.val,by rw [supported_res]; exact t.property.1⟩
  refine Equiv.ofBijective r ⟨?_,?_⟩
  · intro a b hab
    exact (extension_by_zero R F (r b).val (r b).property).unique (congrArg Subtype.val hab) rfl
  · intro s
    obtain ⟨t,ht,_⟩ := extension_by_zero R F s.val s.property
    exact ⟨t,Subtype.ext ht⟩

end CompactMV

end SheafModules

end ANNS.ChapterII
