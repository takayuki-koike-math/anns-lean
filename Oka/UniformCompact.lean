module

public import Oka.UniformSpread

/-! An arbitrary collection of global sections admits a single finite generating subfamily on an open neighbourhood of a compact set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Uniformity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Cut StalkRing StalkModule LocalRank
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W L : Opens X} {I J : Type} [Fintype I] [Fintype J] {p : X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable {T : Type}
variable (D : Thickening R A) (c : ℂ →+* Coeff R ⊤)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A)

variable (s : T → Sec M ⊤) (hM : Coherent R M) {Z : Type}

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem subfamily (e : Z → T) (p : X) :
    spanOf c (s ∘ e) p ≤ spanOf c s p := by
  let _ := structureAt c M p
  exact Submodule.span_mono (range_comp_subset_range e (germs c s trivial))

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem enlarge {F G : Finset T} (h : F ⊆ G) (p : X)
    (e : spanOf c s p = spanOf c (fun j : F => s j.val) p) :
    spanOf c s p = spanOf c (fun j : G => s j.val) p := by
  refine le_antisymm (e.le.trans ?_) (subfamily c s Subtype.val p)
  exact subfamily c (fun j : G => s j.val) (fun i : F => ⟨i.val,h i.property⟩) p

include D a hM

theorem compact {K : Set X} (k : IsCompact K) :
    ∃ (F : Finset T) (V : Opens X), K ⊆ V ∧
      ∀ x ∈ V, spanOf c s x = spanOf c (fun j : F => s j.val) x := by
  refine k.induction_on ⟨∅,⊥,empty_subset _,fun _ h => False.elim h⟩ ?_ ?_ ?_
  · rintro L K i ⟨F,V,hv,e⟩
    exact ⟨F,V,i.trans hv,e⟩
  · rintro L K ⟨F,V,hv,e⟩ ⟨G,W,hw,d⟩
    refine ⟨F ∪ G,V ⊔ W,union_subset_union hv hw,?_⟩
    intro x hx
    rcases (show x ∈ V ∨ x ∈ W from hx) with h | h
    · exact enlarge c s Finset.subset_union_left x (e x h)
    · exact enlarge c s Finset.subset_union_right x (d x h)
  intro p _
  obtain ⟨F,h⟩ := locally_finite D c a hM s p
  obtain ⟨V,i,o,hp⟩ := mem_nhds_iff.mp h
  exact ⟨V,mem_nhdsWithin_of_mem_nhds (o.mem_nhds hp),F,⟨V,o⟩,Subset.rfl,fun _ hx => i hx⟩

theorem inclusion_open (v : Z → Sec M ⊤) :
    IsOpen {x | spanOf c s x ≤ spanOf c v x} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨F,h⟩ := locally_finite D c a hM v p
  filter_upwards [spread D c a hM s (fun j : F => v j.val) p
    (le_trans hp h.self_of_nhds.le),h] with x hx ex
  exact hx.trans ex.ge
end Oka.Grauert.Uniformity
