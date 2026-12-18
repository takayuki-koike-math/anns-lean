module

public import Oka.FibreStalkPieces
public import Oka.AnalyticRingStalk

/-! Ring-valued germ comparison for finite direct images. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U D : Opens X} {j : TopCat.of Y ⟶ TopCat.of X} {p : X}

/-- Ring direct image under a continuous map. -/
abbrev directRing (j : TopCat.of Y ⟶ TopCat.of X)
    (R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)) :=
  ((Opens.map j).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)).obj R

abbrev ringGerms (j : TopCat.of Y ⟶ TopCat.of X)
    (R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)) (h : p ∈ U) :
    Coeff (directRing j R) U →+* (∀ x : Fiber j p, stalk R x.val) :=
  RingHom.pi fun x => germ R (Fibres.atFibre h x).property

theorem ringGerms_res (i : D ≤ U) (h : p ∈ D) (s : Coeff (directRing j R) U) :
    ringGerms j R h (ρ (directRing j R) i s) = ringGerms j R (i h) s :=
  funext fun x => StalkRing.restrict R (pre_le j i) (Fibres.atFibre h x).property s

theorem ringGerms_injective [T2Space Y] (t : FiniteOver j) (h : p ∈ U)
    (s r : Coeff (directRing j R) U) (he : ringGerms j R h s = ringGerms j R h r) :
    ∃ (D : Opens X) (_ : p ∈ D) (i : D ≤ U), ρ (directRing j R) i s = ρ (directRing j R) i r := by
  have k (x : Fiber j p) :
      germ R (Fibres.atFibre h x).property s = germ R (Fibres.atFibre h x).property r :=
    congrFun he x
  choose L hl i l e using fun x => StalkRing.common (k x)
  obtain ⟨D,d,hd,P,a,b,_,cov,_⟩ := FibreStalk.pieces t h L hl
  refine ⟨D,hd,d,?_⟩
  apply R.eq_of_locally_eq' P (pre j D) (fun x => homOfLE (b x))
    (fun y hy => Opens.mem_iSup.mpr (cov y hy))
  intro x
  have u := congrArg (ρ R (a x)) (e x)
  rw [Transfer.rr,Transfer.rr] at u
  change ρ R (b x) (ρ R (pre_le j d) s) = ρ R (b x) (ρ R (pre_le j d) r)
  rw [Transfer.rr,Transfer.rr]
  exact u
end Oka.Grauert.Normalize
