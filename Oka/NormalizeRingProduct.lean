module

public import Oka.NormalizeRingGerms

/-! Canonical ring decomposition of the stalk of a finite direct image, including the empty fibre. -/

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

variable [T2Space Y] (t : FiniteOver j)

include t in
theorem ringGerms_surjective (s : ∀ x : Fiber j p, stalk R x.val) :
    ∃ (D : Opens X) (h : p ∈ D) (r : Coeff (directRing j R) D), ringGerms j R h r = s := by
  choose L _ hl v e using fun x => StalkRing.repr (s x)
    (show x.val ∈ (⊤ : Opens Y) from trivial)
  obtain ⟨D,_,hd,P,i,k,hx,cov,u⟩ := FibreStalk.pieces t
    (show p ∈ (⊤ : Opens X) from trivial) L hl
  obtain ⟨r,hr⟩ := Transfer.glue (SheafOfModules.unit R) k cov u fun x => ρ R (i x) (v x)
  refine ⟨D,hd,r,funext fun x => ?_⟩
  exact (StalkRing.restrict R (k x) (hx x) r).symm.trans
    ((congrArg (germ R (hx x)) (hr x)).trans ((StalkRing.restrict R (i x) (hx x) _).trans (e x)))

include t in
theorem direct_product (R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)) (p : X) :
    ∃ e : stalk (directRing j R) p ≃+* (∀ x : Fiber j p, stalk R x.val),
      ∀ (U : Opens X) (h : p ∈ U) (s : Coeff (directRing j R) U),
        e (germ (directRing j R) h s) = ringGerms j R h s := by
  apply StalkModel.equiv (StalkRing.presheaf (directRing j R)) p (fun _ h => ringGerms j R h)
  · exact fun i h s => ringGerms_res i.le h s
  · intro U h s r e
    obtain ⟨D,hd,i,he⟩ := ringGerms_injective t h s r e
    exact ⟨D,hd,homOfLE i,he⟩
  · exact ringGerms_surjective t
  · exact fun _ h => map_add (ringGerms j R h)
  · exact fun _ h => map_mul (ringGerms j R h)

def directProduct (R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)) (p : X) :
    stalk (directRing j R) p ≃+* (∀ x : Fiber j p, stalk R x.val) :=
  (direct_product t R p).choose

theorem directProduct_germ (h : p ∈ U) (s : Coeff (directRing j R) U) (x : Fiber j p) :
    directProduct t R p (germ (directRing j R) h s) x =
      germ R (Fibres.atFibre h x).property s :=
  congrFun ((direct_product t R p).choose_spec U h s) x
end Oka.Grauert.Normalize
