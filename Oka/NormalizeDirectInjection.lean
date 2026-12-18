module

public import Oka.NormalizeImageFactor
public import Oka.NormalizeDirectAlgebra

/-! Injectivity on direct-image rings and their stalks for a surjective change of source. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}

variable {R S : TopCat.Sheaf RingCat.{0} (TopCat.of X)}

theorem atRingStalk_injective (i : R ⟶ S)
    (h : ∀ U : Opens X, Function.Injective (i.hom.app (op U))) (p : X) :
    Function.Injective (atRingStalk i p) := by
  intro x y e
  obtain ⟨U,t,s,r,rfl,rfl⟩ := StalkRing.pair x y
  rw [atRingStalk_germ,atRingStalk_germ] at e
  obtain ⟨V,hv,l,k,e⟩ := StalkRing.common e
  have n (s : Coeff R U) :
      (i.hom.app (op V)) (ρ R l s) = ρ S l (i.hom.app (op U) s) :=
    congrArg (fun g => g s) (i.hom.naturality (homOfLE l).op)
  have a : ρ R l s = ρ R l r := h V (by rw [n,n]; exact e)
  exact (StalkRing.restrict R l hv s).symm.trans
    ((congrArg (StalkRing.germ R hv) a).trans (StalkRing.restrict R l hv r))

variable {W : Type} [TopologicalSpace W] {C : Functions W}
variable {l : TopCat.of W ⟶ TopCat.of Y}

def changeSource (u : Grauert.Map B A j) (v : Grauert.Map C B l) (p : X) :
    directStalk u p →ₐ[baseStalk A p] directStalk (v.comp u) p where
  toRingHom := atRingStalk (carryRing v j rfl) p
  commutes' x := by
    change atRingStalk (carryRing v j rfl) p (atRingStalk u.ringMap p x) =
      atRingStalk (v.comp u).ringMap p x
    rw [atRingStalk_comp,carryRing_comm (v.comp u) v u rfl]

theorem changeSource_injective (u : Grauert.Map B A j) (v : Grauert.Map C B l)
    (e : Function.Surjective l) (p : X) :
    Function.Injective (changeSource u v p) :=
  atRingStalk_injective (carryRing v j rfl) (fun U => sections_injective v e (pre j U)) p

theorem direct_injective (u : Grauert.Map B A j) (e : Function.Surjective j) (p : X) :
    Function.Injective (algebraMap (baseStalk A p) (directStalk u p)) :=
  atRingStalk_injective u.ringMap (sections_injective u e) p
end Oka.Grauert.Normalize
