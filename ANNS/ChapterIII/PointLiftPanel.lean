module

public import ANNS.ChapterIII.PointLiftRatios

/-! # ANNS III.2.71–72. Affine blow-up coordinates on a domain of arbitrary positive dimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {D : Opens (H (n+1))} {p : D}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open Atlas ChartModel

def centered (p : D) : Center (domain D) p n where
  e := (subchart D p).e.trans (translate p.val)
  admitted := admits_shift ((domain D).admits_chart p) p.val
  mem := ⟨mem_subchart D p p,mem_univ _⟩
  zero := sub_self p.val

def panel (p : D) (i : Fin (n+1)) : Chart (centered p).space :=
  ⟨n+1,(centered p).inner.trans
    (Tautological.coord (basis n) (ProjectiveAtlas.frame (basis n) i))⟩

theorem admitted (p : D) (i : Fin (n+1)) :
    (centered p).atlas.Admits (panel p i) :=
  Atlas.pull_chart (centered p).inner (fun _ => (centered p).inner_hol)
    (fun _ => (centered p).inner_inv) (Tautological.admitted (basis n) _)

def window (p : D) (i : Fin (n+1)) : Opens (H (n+1)) := ChartModel.target (panel p i)

def enter (p : D) (i : Fin (n+1)) : model (window p i) ⟶ (centered p).atlas.object :=
  Atlas.morphism (param_regular (admitted p i))

theorem contains (p : D) (i : Fin (n+1)) (w : H (n+1)) (ht : w (Fin.last n) = 0) :
    w ∈ window p i := by
  refine ⟨mem_univ _,?_⟩
  change Tautological.beta (basis n)
    (Tautological.param (basis n) (ProjectiveAtlas.frame (basis n) i)
      (Slice.first n 1 w) (w (Fin.last n))) ∈ (centered p).e.target
  rw [Tautological.param_beta,ht,zero_smul]
  exact (centered p).target

theorem formula (p : D) (i : Fin (n+1)) (w : window p i) :
    let u : D := (enter p i ≫ (centered p).morphism).val.base w
    (u.val - p.val) i = w.val (Fin.last n) ∧ ∀ j : Fin n,
      (u.val - p.val) (i.succAbove j) = w.val (Fin.last n) * w.val j.castSucc := by
  let c := centered p
  let e := ProjectiveAtlas.frame (basis n) i
  let y := Tautological.param (basis n) e (Slice.first n 1 w.val) (Slice.last n 1 w.val 0)
  have ht : Tautological.beta (basis n) y ∈ c.e.target := w.property.2
  have he : c.e (c.proj (c.inner.symm y)) = Tautological.beta (basis n) y :=
    (congrArg c.e (c.proj_chart y)).trans (c.e.right_inv ht)
  have hf := Tautological.formula_144 (basis n) i (Slice.first n 1 w.val) (Slice.last n 1 w.val 0)
  change c.e (c.proj (c.inner.symm y)) i = _ ∧
    ∀ j : Fin n, c.e (c.proj (c.inner.symm y)) (i.succAbove j) = _
  rw [he]
  exact hf

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates
