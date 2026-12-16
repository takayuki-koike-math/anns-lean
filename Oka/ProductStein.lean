module

public import Oka.ProductSteinCoordinates

/-! Holomorphic convexity, separation and global coordinate systems on a product of Stein spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cartesian
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Stein.Open
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {U : Opens X} {V : Opens Y} {W : Opens (X × Y)}
variable {j : Z ≃ₜ X × Y} {s : I → A.Global} {t : J → B.Global}
variable {w : I ⊕ J → C.Global}


theorem Data.stein (d : Data A B C j) (a : IsStein A) (b : IsStein B) : IsStein C where
  convex K hK := by
    have h := (a.convex _ (hK.image j.continuous.fst)).prod
      (b.convex _ (hK.image j.continuous.snd))
    apply (h.image j.symm.continuous).of_isClosed_subset (C.hull_closed K)
    intro x hx
    exact ⟨j x,⟨hull_maps d.fst hx,hull_maps d.snd hx⟩,j.symm_apply_apply x⟩
  separate x y h := by
    by_cases e : (j x).1 = (j y).1
    · obtain ⟨t,ht⟩ := b.separate (j x).2 (j y).2
        (fun H => h (j.injective (Prod.ext e H)))
      obtain ⟨u,hu⟩ := d.snd t
      exact ⟨u,by rw [hu,hu]; exact ht⟩
    · obtain ⟨s,hs⟩ := a.separate _ _ e
      obtain ⟨u,hu⟩ := d.fst s
      exact ⟨u,by rw [hu,hu]; exact hs⟩
  coordinates x := by
    obtain ⟨I,fI,s,U,hu,hs⟩ := a.coordinates (j x).1
    obtain ⟨J,fJ,t,V,hv,ht⟩ := b.coordinates (j x).2
    choose l hl using fun i => d.fst (s i)
    choose r hr using fun i => d.snd (t i)
    refine ⟨I ⊕ J,inferInstance,Sum.elim l r,region j U V,⟨hu,hv⟩,joint d hs ht ?_ ?_⟩
    · exact fun z => funext fun i => hl i z
    · exact fun z => funext fun i => hr i z
  calculus := d.calculus
end Oka.Grauert.Cartesian
