module

public import Oka.OpenThickening
public import Oka.AnalyticStalkValue
public import Oka.AnalyticStalkOpen

/-! Restriction of a morphism of thickenings and the compatibility of complex constants on open sets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Locality
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Stein.Open
variable (U : Opens Y)



def openLift :
    Layers.Lift (openThick T (pre f U)) (openThick D U) (sub_map g U) where
  σ := partHom u.σ U
  square V a := by
    let i := (eq_pre U f V).le
    change T.map _ (ρ R i (pull u.σ _ a)) =
      ρ A.R i (pull g.ringMap _ (D.map (up U V) a))
    rw [T.map_res,u.square]

abbrev subScalars (c : ℂ →+* Coeff S ⊤) : ℂ →+* Coeff (Open.ring U S) ⊤ :=
  (ρ S (le_top (a := up U ⊤))).comp c

theorem subScalars_map [T2Space Y] (b : Atlas B)
    (c : ℂ →+* Coeff S ⊤) (hc : (D.map ⊤).comp c = b.scalars) :
    ((openThick D U).map ⊤).comp (subScalars U c) = (sub_atlas b U).scalars := by
  ext z
  change D.map _ (ρ S (le_top (a := up U ⊤)) (c z)) = _
  rw [D.map_res,show D.map ⊤ (c z) = b.scalars z from DFunLike.congr_fun hc z]
  apply (onOpen B U).ext
  intro x
  rw [(sub_atlas b U).ev_scalars]
  exact (B.res le_top ⟨x.val.val,(up_mem U x.val).mpr x.property⟩ (b.scalars z)).trans
    (b.ev_scalars z _)

theorem open_eval (D : Thickening S B) (x : U) (s : StalkRing.stalk (Open.ring U S) x) :
    StalkRing.eval D x.val (StalkRing.fromOpen S U x s) =
      StalkRing.eval (openThick D U) x s := by
  obtain ⟨V,_,hv,t,rfl⟩ := StalkRing.repr s (show x ∈ (⊤ : Opens U) from trivial)
  rw [StalkRing.fromOpen_germ,StalkRing.eval_germ,StalkRing.eval_germ]
  rfl
end Oka.Grauert.Locality
