module

public import Oka.FlatGermTransfer
public import Oka.CoverOpenRank

/-! Realizing a finite stalk presentation on one open neighbourhood, with the matrix product zero there. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {U V W T O : Opens Y} {p : Y} {I J K : Type} {n : ℕ}
variable {m : ℕ}

theorem represent_equations {b : Fin n → stalk S p} {a : Fin m → Fin n → stalk S p}
    (h : let _ := StalkRing.ring D p
         Equational (stalk S p) b a) :
    ∃ (V : Opens Y) (hp : p ∈ V) (z : Fin n → Coeff S V) (w : Fin m → Fin n → Coeff S V),
      (∀ j, ∑ i, z i * w j i = 0) ∧ row hp z = b ∧ ∀ j, row hp (w j) = a j := by
  let _ := StalkRing.ring D p
  let t : Fin n ⊕ (Fin m × Fin n) → stalk S p := Sum.elim b (fun p => a p.1 p.2)
  obtain ⟨U,_,hp,s,hs⟩ := Locality.represent_family t (show p ∈ (⊤ : Opens Y) by trivial)
  let z (i : Fin n) := s (Sum.inl i)
  let w (j : Fin m) (i : Fin n) := s (Sum.inr (j,i))
  have hz (i) : StalkRing.germ S hp (z i) = b i := hs _
  have hw (j i) : StalkRing.germ S hp (w j i) = a j i := hs _
  let l (j : Fin m) := ∑ i, z i * w j i
  have e : row hp l = 0 := by
    funext j
    simp only [row,l,Function.comp_apply,map_sum,map_mul,hz,hw,Pi.zero_apply]
    exact h.relation j
  obtain ⟨V,i,hv,r⟩ := row_vanishes e
  refine ⟨V,hv,cut i z,fun j => cut i (w j),?_,(row_cut i hv z).trans (funext hz),
    fun j => (row_cut i hv (w j)).trans (funext (hw j))⟩
  intro j
  have k := congrFun r j
  change ρ S i (∑ i, z i * w j i) = 0 at k
  rw [map_sum] at k
  simp only [map_mul] at k
  exact k
end Oka.Grauert.Perfect
