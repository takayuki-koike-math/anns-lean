module

public import Oka.UniformSumCoherent

/-! Finite subfamilies controlling the join on a neighbourhood of an arbitrary compact set. -/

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
variable (hM : Coherent R M) (K : T → M.Submodule)
variable (h : ∀ t, Coherent R (K t).toSheafOfModules)

include D a hM h

theorem local_bound (p : X) :
    ∃ (F : Finset T) (V : Opens X), p ∈ V ∧
      ∀ L : M.Submodule, (∀ t ∈ F, K t ≤ L) →
        ∀ x ∈ V, stalkImage c (⨆ t, K t) x ≤ stalkImage c L x := by
  obtain ⟨U,V,i,hv,F,e⟩ := local_entries D c K h a hM p
  refine ⟨F.image Sigma.fst,V,hv,fun L l x hx => ?_⟩
  rw [e x hx]
  let _ := structureAt c M x
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  exact into c L _ ((l _ (Finset.mem_image_of_mem _ t.property)) (op U)
    (entry_mem K U t.val)) (i hx)

theorem bound {E : Set X} (he : IsCompact E) :
    ∃ (F : Finset T) (V : Opens X), E ⊆ V ∧
      ∀ L : M.Submodule, (∀ t ∈ F, K t ≤ L) →
        ∀ x ∈ V, stalkImage c (⨆ t, K t) x ≤ stalkImage c L x := by
  refine he.induction_on ⟨∅,⊥,empty_subset _,fun _ _ _ hx => False.elim hx⟩ ?_ ?_ ?_
  · rintro A B l ⟨F,V,i,e⟩
    exact ⟨F,V,l.trans i,e⟩
  · rintro A B ⟨F,V,i,e⟩ ⟨G,W,j,k⟩
    refine ⟨F ∪ G,V ⊔ W,union_subset_union i j,fun L l x hx => ?_⟩
    rcases (show x ∈ V ∨ x ∈ W from hx) with h | h
    · exact e L (fun _ ht => l _ (Finset.mem_union_left _ ht)) x h
    · exact k L (fun _ ht => l _ (Finset.mem_union_right _ ht)) x h
  intro x _
  obtain ⟨F,V,hv,e⟩ := local_bound D c a hM K h x
  exact ⟨V,mem_nhdsWithin_of_mem_nhds (V.isOpen.mem_nhds hv),F,V,Subset.rfl,e⟩
end Oka.Grauert.Uniformity
