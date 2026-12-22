module

public import ANNS.ChapterII.CechLerayComparison
public import ANNS.ChapterII.UnderlyingDescent
public import ANNS.ChapterII.CechLowDegree
public import ANNS.ChapterII.CechLifting
public import ANNS.ChapterII.UnderlyingComparison

/-! # ANNS III.2.206–209. Ordered vertices, edges and triples in Čech degree one -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1810000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.CechOne

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open Set Function
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {I J : Type} {U : I → Opens X} {W : Opens X}
variable {F : AbSheaf X}

def vertices (F : AbSheaf X) (U : I → Opens X) (v : ∀ i, S F.obj (U i)) :
    A F U 0 := fun t => res F.obj (show meet U t ≤ U (t 0) from fun _ hx => hx _) (v _)

def pairs (F : AbSheaf X) (U : I → Opens X) (w : ∀ i j, S F.obj (U i ⊓ U j)) :
    A F U 1 := fun t => res F.obj (show meet U t ≤ U (t 0) ⊓ U (t 1)
      from fun _ hx => ⟨hx _,hx _⟩) (w _ _)

theorem vertices_apply (v : ∀ i, S F.obj (U i)) (i : I) (hi : W ≤ U i) :
    point F.obj U (vertices F U v) i hi = res F.obj hi (v i) := by
  unfold point part vertices
  rw [res_res]

theorem pairs_apply (w : ∀ i j, S F.obj (U i ⊓ U j)) (i j : I)
    (hi : W ≤ U i) (hj : W ≤ U j) :
    edge F.obj U (pairs F U w) i j hi hj = res F.obj (le_inf hi hj) (w i j) := by
  unfold edge part pairs
  rw [res_res]
  rfl

theorem ext {a b : A F U 1}
    (h : ∀ i j, edge F.obj U a i j (show U i ⊓ U j ≤ _ from inf_le_left) inf_le_right =
                edge F.obj U b i j inf_le_left inf_le_right) : a = b := by
  funext t
  obtain ⟨i,j,rfl⟩ : ∃ i j, t = ![i,j] := ⟨t 0,t 1,by funext k;fin_cases k <;> rfl⟩
  let k : meet U ![i,j] ≤ U i ⊓ U j := fun _ hx => ⟨hx 0,hx 1⟩
  have e := congrArg (res F.obj k) (h i j)
  unfold edge part at e
  rwa [res_res,res_res,res_id,res_id] at e

theorem closed_iff (a : A F U 1) :
    d F U 1 a = 0 ↔ ∀ (i j k : I) (W : Opens X)
      (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k),
      edge F.obj U a j k hj hk - edge F.obj U a i k hi hk + edge F.obj U a i j hi hj = 0 := by
  change coboundary F.obj U 1 a = 0 ↔ _
  constructor
  · intro h i j k W hi hj hk
    rw [← delta_one F.obj U a i j k hi hj hk,h]
    exact map_zero _
  intro h
  funext t
  obtain ⟨i,j,k,rfl⟩ : ∃ i j k, t = ![i,j,k] :=
    ⟨t 0,t 1,t 2,by funext u;fin_cases u <;> rfl⟩
  have e := h i j k (meet U ![i,j,k]) (fun _ hx => hx 0) (fun _ hx => hx 1) (fun _ hx => hx 2)
  rw [← delta_one F.obj U a] at e
  unfold part at e
  rwa [res_id] at e

end ANNS.ChapterIII.FiberExpansion.CechOne

