module

public import Oka.FormalLiftsSections
public import Oka.FormalLiftsSupport

/-! Solving a congruence after cutting to the coordinate neighbourhood gives a fibrewise solution. The section need not come from a global section of the source. -/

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

variable [T2Space X] [T2Space Y] (a : Atlas A) (hp : P.closedAt D)

theorem solves_iff (v : E u q c p N) (n : ℕ) :
    Solves u w q c p P a hp v n ↔ LocalTest u w q c p P v n := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨y,rfl⟩ := (excision u M q c p P a hp n).surjective x
    rw [← on_excision,specialize_apply] at hx
    exact ⟨y,(excision u N q c p P a hp n).injective hx⟩
  · rintro ⟨y,hy⟩
    refine ⟨_,(on_excision u w q c p P a hp n y).symm.trans ?_⟩
    exact congrArg (excision u N q c p P a hp n) hy

omit [T2Space X] [T2Space Y] in
def transported (s : Sec N ⊤) : E u 0 c p N :=
  (germOpen u N 0 c p P).symm (vector (openLift u P.U) (subScalars P.U c) P.x
    (localSource (f := f) N P.U) (V := ⊤) trivial (piece (f := f) P.U N s))

theorem congruence_solves (s : Sec N ⊤) (n : ℕ) :
    Solves u w 0 c p P a hp (transported u c p P s) n ↔ LocalCongruence u w p P s n := by
  rw [solves_iff,LocalTest,transported,LinearEquiv.apply_symm_apply]
  exact (congruence_iff (openLift u P.U) (cut (f := f) w P.U) (subScalars P.U c)
    P.x P.list (piece (f := f) P.U N s) n).symm

omit [T2Space X] [T2Space Y] in
theorem recover (s : Sec N ⊤) (h : ∃ x, pushMap u 0 c p w x = transported u c p P s) :
    Around (f := f) w p s := by
  rw [image_iff u w 0 c p P,transported,LinearEquiv.apply_symm_apply] at h
  exact around_open w P.U s P.x ((zero_iff (openLift u P.U) (cut (f := f) w P.U)
    (subScalars P.U c) P.x (piece (f := f) P.U N s)).mp h)
end Oka.Grauert.FormalLifts
