module

public import Oka.LocalGrauert

/-! Composition of a derived direct image with a closed embedding. Exactness after pushing down comes from the existing finite-map theorem. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Stein.Open Montel
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {M : SheafOfModules.{0} A.R}
variable {Z : Type} [TopologicalSpace Z] {D : Functions Z}
variable {j : TopCat.of Y ⟶ TopCat.of Z}
variable (g : Map A B f) (i : Map B D j)


def Map.comp : Map A D (f ≫ j) where
  ringMap := { hom := {
    app V := RingCat.ofHom ((pull g.ringMap (pre j V.unop)).comp (pull i.ringMap V.unop))
    naturality := by
      intro V W k
      ext a
      change pull g.ringMap _ (pull i.ringMap _ (ρ D.R k.unop.le a)) =
        ρ A.R (pre_le f (pre_le j k.unop.le)) (pull g.ringMap _ (pull i.ringMap _ a))
      rw [pull_res g.ringMap (pre_le j k.unop.le),pull_res i.ringMap k.unop.le] } }
  ev := by
    intro V a x
    exact (g.ev (pull i.ringMap V a) x).trans (i.ev _ _)

def direct_comp : direct g.ringMap ⋙ direct i.ringMap ≅ direct (g.comp i).ringMap :=
  Iso.refl _

def finite_composition [T2Space Y] (h : FiniteOver j) (M : SheafOfModules.{0} A.R)
    (q : ℕ) : push i.ringMap (imageModule g q M) ≅ imageModule (g.comp i) q M := by
  let J := injectiveResolution M
  let c := ComplexShape.up ℕ
  let K := ((direct g.ringMap).mapHomologicalComplex c).obj J.cocomplex
  haveI := preserves_homology i.ringMap h
  let t := Functor.mapHomologicalComplexCompIso (direct_comp g i) c
  exact (direct i.ringMap).mapIso (J.isoRightDerivedObj (direct g.ringMap) q) ≪≫
    ((K.sc q).mapHomologyIso (direct i.ringMap)).symm ≪≫
    (HomologicalComplex.homologyFunctor _ c q).mapIso (t.app J.cocomplex) ≪≫
    (J.isoRightDerivedObj _ q).symm

namespace Poly
variable (P : Piece B) (H : IsStein B)
def embed : Map (onOpen B P.outer) (manifold P.V P.D) P.map where
  ringMap := P.scalarMap H
  ev := fun a x => P.ev_pull H a ⟨x.val.val,(Open.up_mem _ _).mpr x.property⟩

theorem proper : IsProperMap P.map := P.embedding.isProperMap

def composite := (Locality.sub_map g P.outer).comp (embed P H)

def push_iso [T2Space Y] (M : SheafOfModules.{0} A.R) (q : ℕ) :
    P.pushed H (imageModule g q M) ≅
      imageModule (composite g P H) q (Open.restrict (pre f P.outer) M) :=
  (direct (P.scalarMap H)).mapIso
    (Locality.open_base_change g.ringMap P.outer M q) ≪≫
      finite_composition (Locality.sub_map g P.outer) (embed P H) P.finiteOver _ _

end Poly

end Oka.Grauert
