module

public import Oka.GenerationGlobal
public import Oka.SteinRestrictions

/-! Realize a regular function on a closed subset by a unique global section of the reduced quotient. Express extension on any neighbourhood using the same section. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Generation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Remmert
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {Z K : Set X} {x : X} {U P : Opens X} {h : Z → ℂ}

def Represents (A : Functions X) (h : Z → ℂ) (s : Sec (QuotientSheaf A Z) ⊤) :=
  ∀ x : Z, value ⟨x.val,trivial⟩ x.property s = h x

theorem quotient (hz : IsClosed Z) (hr : Stein.Regular A Z h) :
    ∃! s : Sec (QuotientSheaf A Z) ⊤, Represents A h s := by
  have hall (x : X) : ∃ U : Opens X, x ∈ U ∧ ∃ b : Coeff A.R U,
      ∀ y : U, ∀ hy : y.val ∈ Z, A.ev y b = h ⟨y.val,hy⟩ := by
    by_cases hx : x ∈ Z
    · exact hr ⟨x,hx⟩
    · exact ⟨⟨Zᶜ,hz.isOpen_compl⟩,hx,0,fun y hy => (y.property hy).elim⟩
  choose W hw b hb using hall
  let t (x : X) := action (quotientMap A Z) (W x) (b x)
  have ht (x : X) (y : W x) (hy : y.val ∈ Z) :
      value y hy (t x) = h ⟨y.val,hy⟩ := (value_map y hy (b x)).trans (hb x y hy)
  have he (i j : X) (V : Opens X) (k : V ≤ W i) (l : V ≤ W j) :
      rst _ k (t i) = rst _ l (t j) := by
    apply values_ext
    intro x hx
    rw [value_res,value_res,ht,ht]
  obtain ⟨s,hs⟩ := rr_glue (under (QuotientSheaf A Z)) W (fun _ => le_top)
    (fun x _ => ⟨x,hw x⟩) t he
  have hv : Represents A h s := by
    intro x
    let q : W x.val := ⟨x.val,hw x⟩
    exact (value_res (A := A) le_top q x.property s).symm.trans
      ((congrArg (value q x.property) (show rst _ le_top s = t x.val from hs _)).trans
        (ht x q x.property))
  exact ⟨s,hv,fun r hr => values_ext _ _ fun y hy =>
    (hr ⟨y,hy⟩).trans (hv ⟨y,hy⟩).symm⟩

def ExtendsNear (A : Functions X) (h : Z → ℂ) (K : Set X) :=
  ∃ U : Opens X, K ⊆ U ∧ ∃ b : Coeff A.R U,
    ∀ y : U, ∀ hy : y.val ∈ Z, A.ev y b = h ⟨y.val,hy⟩

theorem near_iff {s : Sec (QuotientSheaf A Z) ⊤} (hs : Represents A h s) :
    Near (quotientMap A Z) s K ↔ ExtendsNear A h K := by
  constructor
  · rintro ⟨U,i,b,hb⟩
    refine ⟨U,i,b,fun y hy => ?_⟩
    rw [← value_map (A := A) y hy,hb,value_res]
    exact hs ⟨y,hy⟩
  · rintro ⟨U,i,b,hb⟩
    refine ⟨U,i,b,values_ext _ _ ?_⟩
    intro y hy
    rw [value_map,value_res,hb]
    exact (hs ⟨y,hy⟩).symm

theorem extension_iff {s : Sec (QuotientSheaf A Z) ⊤} (hs : Represents A h s) :
    (∃ t : A.Global, ∀ x : Z, A.val t x = h x) ↔
      (∃ t : Sec A.unit ⊤, action (quotientMap A Z) ⊤ t = s) := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,values_ext _ _ fun y hy => (value_map y hy t).trans
      ((ht ⟨y.val,hy⟩).trans (hs ⟨y.val,hy⟩).symm)⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t,fun x => (value_map ⟨x.val,trivial⟩ x.property t).symm.trans (hs x)⟩
end Oka.Grauert.Generation
