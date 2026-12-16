module

public import Oka.UniformSubsum

/-! Stationarity on compacta for directed systems and increasing chains of coherent subsheaves. The equalities hold on all subopens of the neighbourhood. -/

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

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
include c in
theorem equal_on {L N : M.Submodule} (l : L ≤ N)
    (e : ∀ x ∈ V, stalkImage c N x ≤ stalkImage c L x) (i : W ≤ V) :
    N.obj (op W) = L.obj (op W) := by
  refine le_antisymm (fun s hs => (germ_test c L (U := W) s).mpr ?_) (l (op W))
  intro p hp
  exact e p (i hp) (into c N _ hs hp)

include D c a hM h
variable {E : Set X}

theorem finite_sum (he : IsCompact E) :
    ∃ (F : Finset T) (V : Opens X), E ⊆ V ∧
      ∀ W ≤ V, (⨆ t, K t).obj (op W) = (⨆ i : F, K i.val).obj (op W) := by
  obtain ⟨F,V,i,e⟩ := bound D c a hM K h he
  let L := ⨆ j : F, K j.val
  have l : L ≤ ⨆ t, K t := iSup_le fun j => le_iSup K j.val
  have m : ∀ t ∈ F, K t ≤ L := fun t ht => le_iSup (fun j : F => K j.val) ⟨t,ht⟩
  exact ⟨F,V,i,fun _ j => equal_on c l (e L m) j⟩

theorem stationary [Nonempty T] (d : Directed (· ≤ ·) K) (he : IsCompact E) :
    ∃ (t : T) (V : Opens X), E ⊆ V ∧
      ∀ j, K t ≤ K j → ∀ W ≤ V, (⨆ i, K i).obj (op W) = (K j).obj (op W) := by
  obtain ⟨F,V,i,e⟩ := bound D c a hM K h he
  obtain ⟨t,ht⟩ := d.finset_le F
  exact ⟨t,V,i,fun j l _ k => equal_on c (le_iSup K j)
    (e (K j) (fun u hu => (ht u hu).trans l)) k⟩

omit h in
theorem chain {L : ℕ → M.Submodule} (hL : ∀ n, Coherent R (L n).toSheafOfModules)
    (m : Monotone L) (he : IsCompact E) :
    ∃ (n : ℕ) (V : Opens X), E ⊆ V ∧
      ∀ k ≥ n, ∀ W ≤ V, (L k).obj (op W) = (⨆ i, L i).obj (op W) := by
  obtain ⟨n,V,i,e⟩ := stationary D c a hM L hL m.directed_le he
  exact ⟨n,V,i,fun k hk W j => (e k (m hk) W j).symm⟩
end Oka.Grauert.Uniformity
