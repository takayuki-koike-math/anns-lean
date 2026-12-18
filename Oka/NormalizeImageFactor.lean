module

public import Oka.NormalizeAlongComposition
public import Oka.NormalizeDescentUnit
public import Oka.NormalizeRingGerms

/-! Structure ring and module direct images in a holomorphic factorization. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {T : Type} [TopologicalSpace T] {C : Functions T}
variable {l : TopCat.of Y ⟶ TopCat.of T} {k : TopCat.of T ⟶ TopCat.of X}

variable (u : Grauert.Map B A j) (v : Grauert.Map B C l) (w : Grauert.Map C A k)

def moduleFactor (e : l ≫ k = j) :
    direct v.ringMap ⋙ direct w.ringMap ≅ direct u.ringMap :=
  eqToIso (by subst j; rw [SteinFactor.map_unique u (v.comp w)]; rfl)

def ringFactor (e : l ≫ k = j) :
    directRing k (directRing l B.R) ≅ directRing j B.R :=
  eqToIso (congrArg (fun m => directRing m B.R) e)

def carryRing (v : Grauert.Map B C l) (k : TopCat.of T ⟶ TopCat.of X)
    (e : l ≫ k = j) : directRing k C.R ⟶ directRing j B.R :=
  ((Opens.map k).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology T)).map v.ringMap ≫
    (ringFactor (B := B) e).hom

def carryUnit (v : Grauert.Map B C l) (w : Grauert.Map C A k)
    (e : l ≫ k = j) : push w.ringMap (SheafOfModules.unit C.R) ⟶
      push u.ringMap (SheafOfModules.unit B.R) :=
  (direct w.ringMap).map (pullUnit v) ≫
    (moduleFactor u v w e).hom.app (SheafOfModules.unit B.R)

theorem carryRing_comm (e : l ≫ k = j) :
    w.ringMap ≫ carryRing v k e = u.ringMap := by
  subst j
  rw [SteinFactor.map_unique u (v.comp w)]
  rfl

theorem carryUnit_comm (e : l ≫ k = j) :
    pullUnit w ≫ carryUnit u v w e = pullUnit u := by
  subst j
  rw [SteinFactor.map_unique u (v.comp w)]
  rfl
end Oka.Grauert.Normalize
