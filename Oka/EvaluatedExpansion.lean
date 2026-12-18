module

public import Oka.EvaluatedLifting

/-! Sectionwise linear expansions in generators of a direct image and separation of the points of a finite fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Evaluated
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {x y : X}
variable {U W : Opens X} {V D : Opens Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {σ : S ⟶ direct R f}
variable {I : Type} [Fintype I] {s : I → Coeff R (pre f V)}

def Expansion (σ : S ⟶ direct R f) (V : Opens Y) (s : I → Coeff R (pre f V)) : Prop :=
  ∀ L : Opens Y, ∀ i : L ≤ V, ∀ (t : Coeff R (pre f L)) (p : Y), p ∈ L →
    ∃ (D : Opens Y) (l : D ≤ L) (_ : p ∈ D) (a : I → Coeff S D),
      (∑ r, pull σ D (a r) * ρ R (pre_le f (l.trans i)) (s r)) = ρ R (pre_le f l) t

theorem of_finite (σ : S ⟶ direct R f)
    (h : (push σ (SheafOfModules.unit R)).IsFiniteType) (p : Y) :
    ∃ (V : Opens Y) (_ : p ∈ V) (I : Type) (_ : Fintype I)
      (s : I → Coeff R (pre f V)), Expansion σ V s := by
  let M := SheafOfModules.unit R
  obtain ⟨V,hv,I,fi,u,hu⟩ := SiteSections.getSections _ h p
  let s : I → Coeff R (pre f V) := fun i => upstairs σ M V (u i)
  refine ⟨V,hv,I,fi,s,?_⟩
  intro W i t y hw
  obtain ⟨D,j,r,hd,a,ha⟩ := hu W i ((upstairs σ M W).symm t) y hw
  have e := congrArg (upstairs σ M D) ha
  rw [map_sum] at e
  exact ⟨D,j,hd,a,e⟩

def Values (e : Evaluated R) (b : Evaluated S) (σ : S ⟶ direct R f) : Prop :=
  ∀ (V : Opens Y) (s : Coeff S V) (x : pre f V),
    e.ev x (pull σ V s) = b.ev ⟨f x,x.property⟩ s

theorem Expansion.separates [T2Space X] {e : Evaluated R} {b : Evaluated S}
    (g : Expansion σ V s) (v : Values e b σ) (h : FiniteOver f) (x y : pre f V)
    (p : f x = f y) (a : ∀ i, e.ev x (s i) = e.ev y (s i)) : x = y := by
  by_contra ne
  obtain ⟨L,i,u,w,t,ht,hr⟩ := separate e h (show f x.val ∈ V from x.property)
    p.symm (fun r => ne (Subtype.ext r.symm))
  obtain ⟨D,l,d,c,z⟩ := g L i t _ u
  have dy : f y.val ∈ D := p ▸ d
  let m : pre f D := ⟨x.val,d⟩
  let n : pre f D := ⟨y.val,dy⟩
  have hm := congrArg (e.ev m) z
  have hn := congrArg (e.ev n) z
  simp only [map_sum,map_mul,v _ _ _,e.res] at hm hn
  apply (one_ne_zero : (1 : ℂ) ≠ 0)
  refine ht.symm.trans (hm.symm.trans ((Finset.sum_congr rfl ?_).trans (hn.trans hr)))
  exact fun r _ => congrArg₂ (· * ·)
    (congrArg (fun z : D => b.ev z (c r)) (Subtype.ext p)) (a r)
end Oka.Grauert.Evaluated
