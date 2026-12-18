module

public import Oka.FormalLiftsLocalIdeal

/-! Degree zero in elementary terms. Membership in the image on a stalk is exactly solvability on the inverse image of a base neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalLifts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {I : Ideal (stalk S p)} (P : Equations S p I)

def vector (M : SheafOfModules.{0} R) {V : Opens Y} (h : p ∈ V) (s : Sec M (pre f V)) :
    E u 0 c p M :=
  morph c p (zeroth u.σ M).inv (ComplexStalk.germ c (push u.σ M) h ((upstairs u.σ M V).symm s))

theorem vector_map {V : Opens Y} (h : p ∈ V) (s : Sec M (pre f V)) :
    pushMap u 0 c p w (vector u c p M h s) =
      vector u c p N h (action w _ s) := by
  unfold pushMap vector
  rw [← ComplexStalk.comp,Canonical.zeroth_natural,ComplexStalk.comp,morph_germ]
  rfl

theorem vector_res {U V : Opens Y} (h : p ∈ V) (i : V ≤ U) (s : Sec M (pre f U)) :
    vector u c p M h (rst M (pre_le f i) s) = vector u c p M (i h) s :=
  congrArg (morph c p (zeroth u.σ M).inv) (at_res c (M := push u.σ M) i h
    ((upstairs u.σ M U).symm s))

def Around (s : Sec N ⊤) :=
  ∃ V : Opens Y, p ∈ V ∧ ∃ t : Sec M (pre f V), action w _ t = rst N le_top s

include u c in
theorem zero_iff (s : Sec N ⊤) :
    (∃ x, pushMap u 0 c p w x = vector u c p N (V := ⊤) trivial s) ↔ Around (f := f) w p s := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := (ofIso c p (zeroth u.σ M).symm).surjective x
    obtain ⟨V,_,hv,t,rfl⟩ := ComplexStalk.repr y (show p ∈ (⊤ : Opens Y) from trivial)
    change pushMap u 0 c p w (vector u c p M hv (upstairs u.σ M V t)) = _ at hx
    rw [vector_map] at hx
    obtain ⟨W,hw,i,j,e⟩ := ComplexStalk.common ((ofIso c p (zeroth u.σ N).symm).injective hx)
    exact ⟨W,hw,rst M (pre_le f i) (upstairs u.σ M V t),by rw [action_res]; exact e⟩
  · rintro ⟨V,hv,t,ht⟩
    refine ⟨vector u c p M hv t,?_⟩
    rw [vector_map,ht]
    exact vector_res u c p hv (le_top (a := V)) s
end Oka.Grauert.FormalLifts
