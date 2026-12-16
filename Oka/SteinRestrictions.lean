module

public import Oka.SteinPatching

/-! Global holomorphic equations on compacta and extension from analytic subsets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {S : Set X}


def Regular (A : Functions X) (S : Set X) (f : S → ℂ) :=
  ∀ x : S, ∃ U : Opens X, x.val ∈ U ∧ ∃ b : Coeff A.R U,
    ∀ y : U, ∀ h : y.val ∈ S, A.ev y b = f ⟨y.val,h⟩

variable [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]

theorem IsStein.extend (H : IsStein A) (h : AnalyticSubset A S) {f : S → ℂ}
    (hf : Regular A S f) :
    ∃ a : A.Global, ∀ x : S, A.val a x = f x := by
  have hall (x : X) : ∃ U : Opens X, x ∈ U ∧ ∃ b : Coeff A.R U,
      ∀ y : U, ∀ hy : y.val ∈ S, A.ev y b = f ⟨y.val,hy⟩ := by
    by_cases hx : x ∈ S
    · exact hf ⟨x,hx⟩
    · exact ⟨⟨Sᶜ,h.closed.isOpen_compl⟩,hx,0,fun y hy => (y.property hy).elim⟩
  choose V hv a ha using hall
  have he (i j : X) (W : Opens X) (k : W ≤ V i) (l : W ≤ V j) :
      rst A.unit k (a i) - rst A.unit l (a j) ∈ (A.ideal S).obj (op W) := by
    change A.vanishes S (ρ A.R k (a i) - ρ A.R l (a j))
    intro y hy
    rw [map_sub,A.res,A.res,ha i _ hy,ha j _ hy,sub_self]
  obtain ⟨b,hb⟩ := patch_of_vanish (A.ideal S) (H.theoremB (H.ideal_coherent h) Nat.one_pos)
    V (fun x => ⟨x,hv x⟩) a he
  refine ⟨b,fun x => ?_⟩
  have hz : A.vanishes S (ρ A.R (le_top (a := V x.val)) b - a x.val) := hb x
  have e := hz ⟨x,hv x⟩ x.property
  rw [map_sub,A.res,ha _ _ x.property,sub_eq_zero] at e
  exact e

theorem IsStein.equations_near (H : IsStein A) (h : AnalyticSubset A S)
    {K : Set X} (hk : IsCompact K) :
    ∃ (I : Type) (_ : Fintype I) (a : I → A.Global) (U : Opens X), K ⊆ U ∧
      (∀ i, ∀ x ∈ S, A.val (a i) x = 0) ∧
      ∀ x ∈ U, x ∈ S ↔ ∀ i, A.val (a i) x = 0 := by
  obtain ⟨I,fi,g,U,hu,hg⟩ := H.compact_theoremA (H.ideal_coherent h) hk
  let a : I → A.Global := fun i => (g i).val
  have hz (i : I) (x : X) (hx : x ∈ S) : A.val (a i) x = 0 :=
    (show A.vanishes S (a i) from (g i).property) ⟨x,trivial⟩ hx
  refine ⟨I,fi,a,U,hu,hz,fun x hx => ⟨fun hs i => hz i x hs,?_⟩⟩
  intro he
  by_contra hn
  let W : Opens X := U ⊓ ⟨Sᶜ,h.closed.isOpen_compl⟩
  let t : Sec (A.vanishingIdeal S) W :=
    ⟨(1 : Coeff A.R W),show A.vanishes (W := W) S 1 from fun y hy => (y.property.2 hy).elim⟩
  obtain ⟨T,k,ht,b,hb⟩ := hg (W := W) inf_le_left t x ⟨hx,hn⟩
  have e := congrArg (fun c : Sec (A.vanishingIdeal S) T => c.val) hb
  dsimp only at e
  rw [Submodule.coe_sum] at e
  change (∑ i, b i * ρ A.R le_top (a i)) = ρ A.R k 1 at e
  have v := congrArg (A.ev ⟨x,ht⟩) e
  rw [map_sum,map_one,map_one] at v
  have hzero (i : I) : A.ev ⟨x,ht⟩ (b i * ρ A.R le_top (a i)) = 0 := by
    rw [map_mul,A.res,show A.ev ⟨x,trivial⟩ (a i) = 0 from he i,mul_zero]
  simp only [hzero,Finset.sum_const_zero,zero_ne_one] at v

end Oka.Stein
