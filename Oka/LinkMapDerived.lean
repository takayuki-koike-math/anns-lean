module

public import Oka.LinkMapStalk
public import Oka.AdicDerivedMaps

/-! The class maps from the actual finite cover intertwine the cochain map with the derived functor on stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk Cech Cartan Serre Resolution Canonical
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
variable (b : Atlas B) (q : ℕ) (t : M ⟶ N)

theorem iso_inverse :
    (Cech.iso u.σ (injectiveResolution M) q).inv ≫ ((direct u.σ).rightDerived q).map t =
      ShortComplex.homologyMap (scMap t (injectiveResolution M) (injectiveResolution N) u.σ q) ≫
        (Cech.iso u.σ (injectiveResolution N) q).inv := by
  rw [← cancel_mono (Cech.iso u.σ (injectiveResolution N) q).hom,Category.assoc,
    Canonical.iso_natural,← Category.assoc,Iso.inv_hom_id,Category.id_comp,Category.assoc,
    Iso.inv_hom_id,Category.comp_id]

theorem GoodCover.classes_natural (r : GoodCover R B f Ω l)
    (hM : Coherent R M) (hN : Coherent R N)
    (h : Carries M (pre f O) (l.toFinset.sup Ω)) (k : Carries N (pre f O) (l.toFinset.sup Ω))
    (hp : p ∈ O) :
    let _ := StalkRing.ring D p
    ∀ (x : ((terms u c Ω l p M).d (q+1)).ker) (y : ((terms u c Ω l p N).d (q+1)).ker),
      (cochainMap u c Ω l p t).apply (q+1) x.val = y.val →
      Adic.pushMap u q c p t ((r.classes u c b hM h hp q).cl x) =
        (r.classes u c b hN k hp q).cl y := by
  let _ := StalkRing.ring D p
  dsimp only
  intro x y e
  have eq := chart_natural u c b q t r hM hN h k hp x y e
  change morph c p (((direct u.σ).rightDerived q).map t)
    (morph c p (Cech.iso u.σ (injectiveResolution M) q).inv
      (Perfect.classes c (chart u M Ω l q b h (fun _ hv => r hM hv)) hp x)) =
    morph c p (Cech.iso u.σ (injectiveResolution N) q).inv
      (Perfect.classes c (chart u N Ω l q b k (fun _ hv => r hN hv)) hp y)
  rw [← ComplexStalk.comp,iso_inverse,ComplexStalk.comp,eq]
end Oka.Grauert.Perfect
