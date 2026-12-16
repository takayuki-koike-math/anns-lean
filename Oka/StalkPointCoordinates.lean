module

public import Oka.StalkGenerators
public import Oka.LocalJets

/-! A finite system of sections on a thickening isolating a chosen point on arbitrarily small neighbourhoods. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Locality
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y}
variable (D : Thickening S B)
open Stein.Open StalkRing StalkModule Adic


theorem lifted_coordinates (b : Atlas B) (hp : p ∈ W) :
    ∃ (U : Opens Y) (_ : U ≤ W) (_ : p ∈ U) (K : Type) (_ : Fintype K)
      (a : K → Coeff S U), ∀ y : U, (∀ k, B.ev y (D.map U (a k)) = 0) ↔ y.val = p := by
  obtain ⟨V,i,hv,K,fK,s,_,hs,_⟩ := centred b p hp
  obtain ⟨U,j,hu,a,ha⟩ := D.lift_coeff (U := up V ⊤) s (up_top V hv)
  refine ⟨U,(j.trans (up_le V)).trans i,hu,K,fK,a,?_⟩
  intro y
  let z : V := ⟨y.val,up_le V (j y.property)⟩
  have e (k : K) : B.ev y (D.map U (a k)) = (onOpen B V).val (s k) z := by
    rw [ha,B.res]
    rfl
  simp only [e]
  exact hs z

theorem isolate (b : Atlas B) (hp : p ∈ W) :
    ∃ (U : Opens Y) (_ : U ≤ W) (_ : p ∈ U), ∀ (V : Opens Y) (_ : V ≤ U) (hv : p ∈ V),
      ∃ l : List (Coeff (Open.ring V S) ⊤),
        Only (openThick D V) l (⟨p,hv⟩ : V) ∧ Vanishes (openThick D V) l (⟨p,hv⟩ : V) := by
  obtain ⟨U,i,h,K,fK,a,ha⟩ := lifted_coordinates D b hp
  refine ⟨U,i,h,?_⟩
  intro V j hv
  let t : K → Coeff (Open.ring V S) ⊤ := fun k => ρ S ((up_le V).trans j) (a k)
  let l := Finset.univ.toList.map t
  have e (y : V) (k : K) :
      Parameter.value (openThick D V) (t k) y = B.ev ⟨y.val,j y.property⟩ (D.map U (a k)) := by
    change B.ev ⟨y.val,(up_mem V y).mpr trivial⟩
      (D.map (up V ⊤) (ρ S ((up_le V).trans j) (a k))) = _
    rw [D.map_res,B.res]
  refine ⟨l,?_,?_⟩
  · intro y hy
    apply Subtype.ext
    apply (ha ⟨y.val,j y.property⟩).mp
    intro k
    rw [← e]
    exact hy _ (List.mem_map_of_mem (by simp))
  · intro z hz
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hz
    rw [e]
    exact (ha ⟨p,h⟩).mpr rfl k

end Oka.Grauert.Locality
