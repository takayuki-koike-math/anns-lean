module

public import Oka.CoverOpenStalk

/-! Compatibility on the stalk with the Čech differential in positive terms, and the zero initial term. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence RingTheory.Sequence Stein.Open Locality LocalAdic LocalBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable (U : Opens Y) {Z Z' : Opens U}
variable (M Ω l) (x : U)

theorem openTerm_comm (n : ℕ) (v : G c (Cech.sheaf u.σ M Ω l n) x.val) :
    openTerm u M Ω l c U x (n+1) (morph c x.val (Cech.differential u.σ M Ω l n) v) =
      morph (subScalars U c) x
        (Cech.differential (openLift u U).σ (localSource (f := f) M U)
          (pieces (pre f U) Ω) l n) (openTerm u M Ω l c U x n v) := by
  obtain ⟨y,rfl⟩ := (StalkModule.fromOpen c (Cech.sheaf u.σ M Ω l n) U x).surjective v
  obtain ⟨Z,_,h,s,rfl⟩ := ComplexStalk.repr y (show x ∈ (⊤ : Opens U) from trivial)
  rw [StalkModule.fromOpen_germ,morph_germ,openTerm_germ,openTerm_germ,morph_germ]
  exact congrArg (ComplexStalk.germ (subScalars U c) (localSheaf u M Ω l U (n+1)) h)
    (narrow_δ (eq_pre U f Z).le (show Co M Ω (pre f (Open.up U Z)) l n from s)).symm

theorem initial_zero (p : Y) :
    Subsingleton (G c (term u Ω l M 0) p) := by
  have e : 𝟙 (term u Ω l M 0) = 0 :=
    (isZero_zero (SheafOfModules.{0} S)).eq_of_src _ _
  have h (x : G c (term u Ω l M 0) p) : x = 0 := by
    obtain ⟨V,_,hv,s,rfl⟩ := ComplexStalk.repr x (show p ∈ (⊤ : Opens Y) from trivial)
    rw [← ComplexStalk.id c (ComplexStalk.germ c _ hv s),e,morph_germ]
    exact ComplexStalk.at_zero c hv
  exact ⟨fun x y => (h x).trans (h y).symm⟩

def trivialEquiv {F H : Type} [AddCommGroup F] [AddCommGroup H]
    (a : Subsingleton F) (b : Subsingleton H) : F ≃+ H where
  toFun _ := 0
  invFun _ := 0
  left_inv _ := a.elim _ _
  right_inv _ := b.elim _ _
  map_add' _ _ := b.elim _ _
end Oka.Grauert.Perfect
