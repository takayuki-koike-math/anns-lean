module

public import Oka.SubspaceInclusion

/-! Every germ on an open part of an induced subspace extends to its ambient open. This identifies the two orders of taking open and induced subspaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}
variable {J : Type} [Fintype I] [Fintype J] {s : I → Sec M U} {i : V ≤ U} {t : J → Row S I V}

theorem extends_piece (B : Functions Y) (E : Set Y) (U : Opens Y) :
    SteinFactor.Extends (onOpen (B.induced E) (cut E U)) (onOpen B U) (piece E U) := by
  intro P s x
  let V := cut E U
  obtain ⟨Q,hq,hx,W,k,t,e⟩ := Induced.rep (A := B) (S := E)
    (Y := Open.up V P) s x.val.val ((Open.up_mem V x.val).mpr x.property)
  let L := Open.down V Q
  have i : L ≤ P := Open.lift V hq
  have a : L ≤ pre (piece E U) (Open.down U W) :=
    fun y hy => k ⟨y.val,hy⟩
  refine ⟨L,i,hx,Open.down U W,a,ρ B.R (Open.cut U W) t,fun y => ?_⟩
  change _ = B.ev _ (ρ B.R (Open.cut U W) t)
  rw [B.res]
  exact (e ⟨y.val.val,y.property⟩).symm

theorem stein_piece [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    (hv : SteinOpen B U) (h : AnalyticSubset (onOpen B U) {x : U | x.val ∈ E}) :
    SteinOpen (B.induced E) (cut E U) := by
  let _ := U.isOpen.locallyCompactSpace
  rw [← piece_range] at h
  exact SteinFactor.stein_homeo
    (SteinFactor.range_chart (holomorphicPiece E B U) (piece_embedding E U) (extends_piece B E U))
    (IsStein.induced hv h)
end Oka.Grauert.Restriction
