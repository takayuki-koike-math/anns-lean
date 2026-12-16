module

public import Oka.RemmertEmbedded
public import Oka.GrauertProperSupport
public import Oka.SupportDirect

/-! Properness may be imposed on just the analytic subset. Identify the closed support of its function sheaf and of its direct image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {E : Set X}



namespace Remmert

theorem quotient_support (A : Functions X) (E : Set X) :
    moduleSupport (QuotientSheaf A E) = closure E := by
  apply Set.Subset.antisymm
  · intro p hp
    by_contra hn
    let U : Opens X := ⟨(closure E)ᶜ,isClosed_closure.isOpen_compl⟩
    refine hp ⟨U,hn,?_⟩
    intro V i s
    choose W k hw a ha using fun x : V =>
      epi_lifts (quotientMap A E) inferInstance V s x x.property
    apply local_eq _ k (fun x hx => ⟨⟨x,hx⟩,hw ⟨x,hx⟩⟩)
    intro x
    rw [rst_zero,← ha]
    apply (quotient_zero_iff E (V := W x) (A := A) (a x)).mpr
    exact fun y hy => (i (k x y.property) (subset_closure hy)).elim
  · apply closure_minimal _ (support_closed _)
    rintro x hx ⟨V,hv,h⟩
    have hz := (quotient_zero_iff E (A := A) (1 : Coeff A.R V)).mp (h le_rfl _)
    exact one_ne_zero ((map_one (A.ev ⟨x,hv⟩)).symm.trans (hz ⟨x,hv⟩ hx))

theorem push_support (g : Map A B f) (E : Set X) :
    moduleSupport (push g.ringMap (QuotientSheaf A E)) = closure (f '' E) := by
  apply Set.Subset.antisymm
  · intro p hp
    have hu : p ∈ moduleSupport (((direct g.ringMap).rightDerived 0).obj (QuotientSheaf A E)) :=
      fun ⟨V,hv,h⟩ => hp ⟨V,hv,ZeroOn.iso (zeroth g.ringMap _).symm h⟩
    apply support_direct_le g.ringMap _ 0 isClosed_closure _ hu
    rw [quotient_support]
    exact image_closure_subset_closure_image f.hom.continuous
  · apply closure_minimal _ (support_closed _)
    rintro y hy ⟨V,hv,h⟩
    have hz := (image_zero_iff g E V 1).mp (h le_rfl _)
    exact one_ne_zero ((map_one (B.ev ⟨y,hv⟩)).symm.trans (hz ⟨y,hv⟩ hy))

theorem support_proper (A : Functions X) (hc : IsClosed E)
    (hf : IsProperMap (fun x : E => f x.val)) : ProperSupport f (QuotientSheaf A E) := by
  unfold ProperSupport
  rw [quotient_support,hc.closure_eq]
  exact hf

end Remmert

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

theorem remmert_on_subset (g : Map A B f) (a : Atlas A) (b : Atlas B)
    (h : AnalyticSubset A E) (hf : IsProperMap (fun x : E => f x.val)) :
    AnalyticSubset B (f '' E) := by
  have hp := Remmert.support_proper (f := f) A h.closed hf
  have hc := hp.closed_image
  rw [Remmert.quotient_support,h.closed.closure_eq] at hc
  apply Remmert.analytic_of_finite hc
  apply Remmert.ideal_finite_of_push g
  exact coherent_via_iso (zeroth g.ringMap _).symm
    (proper_on_support g a b hp (Remmert.quotient_coherent a h) 0)

end Oka.Grauert
