module

public import Oka.FibreIsolatedNeighbourhood

/-! A neighbourhood of an isolated point of its fibre avoids even the closure of the off-diagonal relation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibrePairs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cartan Remmert Fibres
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Map A B f}
variable {Z E : Set X} {p : Y} {x y : X} {U W : Opens X} {V D : Opens Y}
variable {I : Type} [Fintype I]


theorem agree_locally (hz : IsClosed Z) (hf : IsProperMap (fun x : Z => f x.val))
    (H : ∀ x : points Z f p, x.val ∈ U) (s : Coeff A.R U) (x y : points Z f p)
    (h : Agree A f Z x.val y.val) :
    A.ev ⟨x.val,H x⟩ s = A.ev ⟨y.val,H y⟩ s := by
  have e := (agree_iff x y).mp h _ (extend hz hf H (action (quotientMap A Z) U s))
  rwa [value_map,value_map] at e

theorem separated (hz : IsClosed Z) (hf : IsProperMap (fun x : Z => f x.val))
    (d : Disjoint (U : Set X) (W : Set X)) (hs : SeparatesOn A U)
    (H : ∀ x : points Z f p, x.val ∈ U ⊔ W) (x y : points Z f p)
    (hx : x.val ∈ U) (h : Agree A f Z x.val y.val) : x.val = y.val := by
  by_contra hn
  rcases H y with hy|hy
  · obtain ⟨t,ht,hv⟩ := hs ⟨x.val,hx⟩ ⟨y.val,hy⟩ (fun e => hn (congrArg (fun z : U => z.val) e))
    obtain ⟨s,i,_⟩ := one_side A d t
    have e := agree_locally hz hf H s x y h
    exact one_ne_zero (ht.symm.trans ((i ⟨x.val,hx⟩).symm.trans
      (e.trans ((i ⟨y.val,hy⟩).trans hv))))
  · obtain ⟨s,i,j⟩ := one_side A d 1
    have e := agree_locally hz hf H s x y h
    exact one_ne_zero (((i ⟨x.val,hx⟩).trans (map_one _)).symm.trans
      (e.trans (j ⟨y.val,hy⟩)))

theorem residual_nonisolated [T1Space X] [NormalSpace X] [T1Space Y]
    (a : Atlas A) (hz : IsClosed Z) (hf : IsProperMap (fun x : Z => f x.val))
    {z : X × X} (h : z ∈ residual A f Z) : z.1 ∈ exceptional f Z := by
  by_contra hn
  obtain ⟨U,W,V,hu,hv,d,hs,H⟩ := isolate (f := f) a hz hf hn
  let D := U ⊓ pre f V
  obtain ⟨w,hw,⟨⟨⟨hx,hy⟩,e⟩,t⟩,k⟩ := (mem_closure_iff.mp h)
    _ (D.isOpen.preimage continuous_fst) (show z.1 ∈ D from ⟨hu,hv⟩)
  let x : points Z f (f w.1) := ⟨w.1,hx,rfl⟩
  let y : points Z f (f w.1) := ⟨w.2,hy,e.symm⟩
  have c (u : points Z f (f w.1)) : u.val ∈ U ⊔ W :=
    H _ u.property.1 (by rw [show f u.val = f w.1 from u.property.2]; exact hw.2)
  exact k (separated hz hf d hs c x y hw.1 t)
end Oka.Grauert.FibrePairs
