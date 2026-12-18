module

public import Oka.FlatCutQuotient

/-! Fibre rank over a possibly singular local ring, using a termwise flat comparison. -/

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
variable (d : ℂ →+* Coeff R ⊤) {L : SheafOfModules.{0} R} {x : X} {m : ℕ}
variable (p) (r : GoodCover R B f Ω l) (b : Atlas B)
variable (hM : Coherent R M) {s : List (Coeff S ⊤)}

theorem Translation.flat {R S : Type} [CommRing R] [CommRing S] {φ : R ≃+* S}
    {C : Cochains R} {E : Cochains S} (e : Translation φ C E) (h : TermFlat C) :
    TermFlat E :=
  fun i => (LocalBase.flat_congr φ (e.atTerm i) (e.smul i)).mp (h i)

include b r hM in
theorem GoodCover.rank_modulo (h : Carries M (pre f O) (l.toFinset.sup Ω))
    (hp : p ∈ O) (e : germIdeal p s = maximal D p)
    (hc : (StalkRing.eval D p).comp (StalkModule.constants c p) = RingHom.id ℂ)
    (ht : let _ := StalkRing.ring D p
          TermFlat (terms u c Ω l p M)) (q : ℕ) :
    let _ := StalkRing.ring D p
    RankLaw (StalkRing.eval D p) (terms u c Ω l p M) q
      (Module.finrank ℂ (G c (Parameter.image u (Adic.Q u M s) q) p)) := by
  let _ := StalkRing.ring D p
  have w := r.modulo u p c b hM s
  have H := r.classes u c b (M := Adic.Q u M s) (Adic.coherent T M hM _)
    (GoodCover.carries h (Adic.support T M (s.map (pull u.σ ⊤)))) hp q
  dsimp only at w ⊢
  rw [e] at w
  intro I J K fJ A B a b v x y
  exact Perfect.dimension hc (v.modulo w ht) x y H
end Oka.Grauert.Perfect
