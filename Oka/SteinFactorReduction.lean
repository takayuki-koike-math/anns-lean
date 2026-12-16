module

public import Oka.SteinFinite

/-! The Remmert reduction when there is a proper holomorphic map to a Stein space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SteinFactor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {C : Functions W}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {U D : Opens X} {V L : Opens Y}
variable {I : Type} [Fintype I]
open Stein.Open

variable {j : TopCat.of X ⟶ TopCat.of W}

theorem hull (u : Map A C j) (hu : FullPull A C j) (K : Set X) :
    A.hull K = j ⁻¹' C.hull (j '' K) := by
  refine Subset.antisymm (hull_maps (j := j) (A := A) (B := C)
    (fun t => ⟨pullGlobal u t,val_pull u t⟩)) ?_
  intro x hx s r h
  let i : pre j ⊤ ≤ (⊤ : Opens X) := le_top
  obtain ⟨t,ht⟩ := hu.lift ⊤ (ρ A.R i s)
  have e (y : X) : A.val s y = C.val t (j y) :=
    (A.res i ⟨y,trivial⟩ s).symm.trans (ht ⟨y,trivial⟩)
  rw [e]
  apply hx t r
  rintro _ ⟨y,hy,rfl⟩
  rw [← e]
  exact h y hy

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (g : Map A B f) (hf : IsProperMap f)
include a b g hf

theorem constant_on_components (x y : X) (e : point f x = point f y) (s : A.Global) :
    A.val s x = A.val s y := by
  let i : pre f ⊤ ≤ (⊤ : Opens X) := le_top
  exact (A.res i ⟨x,trivial⟩ s).symm.trans
    ((equal_values a b g hf (V := ⊤) (ρ A.R i s) ⟨x,trivial⟩ ⟨y,trivial⟩ e).trans
    (A.res i ⟨y,trivial⟩ s))

theorem universal_stein (u : Map A C j) (h : IsStein C) :
    ∃! r : TopCat.of (Middle f) ⟶ TopCat.of W,
      Nonempty (Map (functions a b g hf) C r) ∧ π f ≫ r = j := by
  have d (x y : X) (e : point f x = point f y) : j x = j y := by
    by_contra ne
    obtain ⟨t,ht⟩ := h.separate _ _ ne
    exact ht ((val_pull u t x).symm.trans ((constant_on_components a b g hf x y e
      (pullGlobal u t)).trans (val_pull u t y)))
  let r := comparison j d
  have t : π f ≫ r = j := triangle _
  have v : Map A C (π f ≫ r) := t.symm ▸ u
  exact ⟨r,⟨⟨(descent a b g hf).descended r v⟩,t⟩,fun _ hy => unique (hy.2.trans t.symm)⟩

variable (H : IsStein B)
include H

theorem equality_iff (x y : X) : point f x = point f y ↔ ∀ s : A.Global, A.val s x = A.val s y := by
  refine ⟨constant_on_components a b g hf x y,fun d => ?_⟩
  by_contra ne
  obtain ⟨t,ht⟩ := (stein a b g hf H).separate _ _ ne
  let u := connectedMap a b g hf
  exact ht ((val_pull u t x).symm.trans ((d (pullGlobal u t)).trans (val_pull u t y)))

theorem convex (K : Set X) (hk : IsCompact K) : IsCompact (A.hull K) := by
  rw [hull (connectedMap a b g hf) (descent a b g hf).full]
  exact (proper_point a b g hf).isCompact_preimage ((stein a b g hf H).convex _
    (hk.image (π f).hom.continuous))
end Oka.Grauert.SteinFactor
