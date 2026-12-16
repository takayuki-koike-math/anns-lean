module

public import Oka.GenerationDetection
public import Oka.ParameterUnits
public import Oka.Remmert

/-! Outside a closed set, global generation of its reduced ideal at a given point says exactly that one global function separates the point from the set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Generation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Remmert Thickening
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {x y : X} {Z E : Set X} {U P : Opens X}
variable (T : Thickening R A)

abbrev ideal (T : Thickening R A) (E : Set X) := (Layers.forget T).obj (A.vanishingIdeal E)

def Separates (A : Functions X) (E : Set X) (x : X) :=
  ∃ s : A.Global, A.vanishes E s ∧ A.val s x ≠ 0

include T in
theorem separates (he : IsClosed E) (hx : x ∉ E) (hg : Generated (ideal T E) x) :
    Separates A E x := by
  by_contra h
  let v := (Layers.forget T).map ((A.ideal E).ι ≫ quotientMap A {x})
  have hv : Killed v := by
    intro s
    let t : Sec (A.vanishingIdeal E) ⊤ := s
    change action (quotientMap A {x}) ⊤ t.val = 0
    apply (quotient_zero_iff _ _).mpr
    rintro ⟨z,hz⟩ (e : z = x)
    subst z
    exact Classical.byContradiction fun k => h ⟨t.val,t.property,k⟩
  let W : Opens X := ⟨Eᶜ,he.isOpen_compl⟩
  let t : Sec (A.vanishingIdeal E) W :=
    ⟨(1 : Coeff A.R W),fun y hy => (y.property hy).elim⟩
  obtain ⟨P,l,hp,e⟩ := local_zero (U := W) hg hv t hx
  change rst (QuotientSheaf A {x}) l (action (quotientMap A {x}) W (1 : Coeff A.R W)) = 0 at e
  have z := congrArg (value ⟨x,hp⟩ (mem_singleton x)) e
  rw [value_zero,value_res,value_map,map_one] at z
  exact one_ne_zero z

theorem generated_ideal (a : Atlas A) (h : Separates A E x) : Generated (ideal T E) x := by
  obtain ⟨s,hs,hx⟩ := h
  let g : Sec (A.vanishingIdeal E) ⊤ := ⟨s,hs⟩
  obtain ⟨V,hv,t,ht⟩ := a.inverse x s hx
  intro U w hu
  let y : Sec (A.vanishingIdeal E) U := w
  let i : V ⊓ U ≤ U := inf_le_right
  let j : V ⊓ U ≤ V := inf_le_left
  obtain ⟨P,k,hp,r,hr⟩ := T.onto (ρ A.R i y.val * ρ A.R j t) x ⟨hv,hu⟩
  have e : r • rst (ideal T E) (le_top (a := P)) g = rst (ideal T E) (k.trans i) w := by
    apply Subtype.ext
    change T.map P r * ρ A.R (le_top (a := P)) s = ρ A.R (k.trans i) y.val
    change T.map P r = ρ A.R k _ at hr
    rw [hr,← Transfer.rr k (j.trans (le_top (a := V))) s,← map_mul,
      mul_assoc,← Transfer.rr j (le_top (a := V)) s,← map_mul,ht,map_one,mul_one,Transfer.rr]
  exact ⟨P,k.trans i,hp,e ▸ Submodule.smul_mem _ r (Submodule.subset_span ⟨g,rfl⟩)⟩

theorem ideal_iff (a : Atlas A) (he : IsClosed E) (hx : x ∉ E) :
    Generated (ideal T E) x ↔ Separates A E x :=
  ⟨separates T he hx,generated_ideal T a⟩
end Oka.Grauert.Generation
