module

public import Oka.EvaluatedIso
public import Oka.ModuleFlasque
public import Oka.AbGlue

/-! A closed map inducing an isomorphism of evaluated sheaves is surjective and has connected fibres. -/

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
variable {e : Evaluated R} {b : Evaluated S}
variable {Z : Type} [TopologicalSpace Z] {H : TopCat.Sheaf RingCat.{0} (TopCat.of Z)}
variable {k : TopCat.of Y ⟶ TopCat.of Z} {c : Evaluated H}
variable {u : H ⟶ direct (direct R f) k}

variable {z : Y}

theorem shrink (m : IsClosedMap f) (h : ∀ x : Fiber f z, x.val ∈ U) :
    ∃ V : Opens Y, z ∈ V ∧ pre f V ≤ U := by
  have d := m _ U.isOpen.isClosed_compl
  refine ⟨⟨_,d.isOpen_compl⟩,?_,?_⟩
  · rintro ⟨x,hx,e⟩
    exact hx (h ⟨x,e⟩)
  intro x hx
  exact Classical.byContradiction fun n => hx ⟨x,n,rfl⟩

theorem onto (b : Evaluated S) (m : IsClosedMap f) (h : IsIso σ) :
    Function.Surjective f := by
  intro y
  by_contra n
  obtain ⟨U,hy,u⟩ := shrink (z := y) (U := ⊥) m (fun x => (n ⟨x.val,x.property⟩).elim)
  have a : (1 : Coeff S U) = 0 := ((iso_iff σ).mp h U).injective
    (empty_eq (SheafOfModules.unit R) (D := pre f U) (fun _ e => u e) _ _)
  have k := congrArg (b.ev ⟨y,hy⟩) a
  rw [map_one,map_zero] at k
  exact one_ne_zero k

theorem preconnected [NormalSpace X] [T1Space Y]
    (v : Values e b σ) (m : IsClosedMap f) (h : IsIso σ) (z : Y) :
    _root_.IsPreconnected (Fiber f z) := by
  have k : IsClosed (Fiber f z) := isClosed_singleton.preimage f.hom.continuous
  apply isPreconnected_closed_iff.mpr
  rintro L N hl hn cov ⟨a,ha⟩ ⟨c,hc⟩
  by_contra w
  have i : Disjoint (Fiber f z ∩ L) (Fiber f z ∩ N) :=
    Set.disjoint_left.mpr fun x s t => w ⟨x,s.1,s.2,t.2⟩
  obtain ⟨U,W,o,l,r,t,d⟩ := normal_separation (k.inter hl) (k.inter hn) i
  let P : Opens X := ⟨U,o⟩
  let Q : Opens X := ⟨W,l⟩
  obtain ⟨V,hv,j⟩ := shrink (z := z) (U := P ⊔ Q) m (by
    intro x
    rcases cov x.property with h|h
    · exact Or.inl (r ⟨x.property,h⟩)
    exact Or.inr (t ⟨x.property,h⟩))
  let M := SheafOfModules.unit R
  obtain ⟨s,hs,ht⟩ := Cartan.glue_two (U := P) (W := Q) (under M)
    (1 : Coeff R P) (0 : Coeff R Q)
    (empty_eq M (D := P ⊓ Q) (fun _ u => disjoint_left.mp d u.1 u.2) _ _)
  change ρ R le_sup_left s = (1 : Coeff R P) at hs
  change ρ R le_sup_right s = (0 : Coeff R Q) at ht
  obtain ⟨u,p⟩ := ((iso_iff σ).mp h V).surjective (ρ R j s)
  have za : f a = z := ha.1
  have zc : f c = z := hc.1
  let x : pre f V := ⟨a,show f a ∈ V by rw [za]; exact hv⟩
  let y : pre f V := ⟨c,show f c ∈ V by rw [zc]; exact hv⟩
  have g : e.ev x (pull σ V u) = e.ev y (pull σ V u) :=
    (v _ _ x).trans ((congrArg (fun t : V => b.ev t u)
      (Subtype.ext (za.trans zc.symm))).trans (v _ _ y).symm)
  rw [p,e.res,e.res] at g
  have f₁ := e.res (show P ≤ P ⊔ Q from le_sup_left) ⟨a,r ha⟩ s
  have f₀ := e.res (show Q ≤ P ⊔ Q from le_sup_right) ⟨c,t hc⟩ s
  rw [hs,map_one] at f₁
  rw [ht,map_zero] at f₀
  exact one_ne_zero (f₁.trans (g.trans f₀.symm))

theorem connected [NormalSpace X] [T1Space Y]
    (v : Values e b σ) (m : IsClosedMap f) (h : IsIso σ) (z : Y) :
    _root_.IsConnected (Fiber f z) :=
  ⟨onto b m h z,preconnected v m h z⟩
end Oka.Grauert.Evaluated
