module

public import Oka.ProjectiveFamilySpecial

/-! Away from the distinguished point the ideal induces the structure sheaf of the sphere. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein ProjectiveLine
open scoped Oka.Grauert.ProjectiveLine
open Curve
local instance : LocallyCompactSpace LineSupport.Line := isClosed_univ.locallyCompactSpace
variable (b : Base) (D : Set Sphere) {p : Base} {U V : Opens Total}


abbrev away (p : Base) := inc b D ≫ restrictTo p

abbrev avoids (p : Base) : Opens Total :=
  pre π (⟨{p}ᶜ,isClosed_singleton.isOpen_compl⟩ : Opens Base)

theorem epi_away (hp : p ≠ b) : Epi (away b D p) := by
  apply epi_of_lifts
  intro U t x hx
  let u : Coeff O.R (pre (slice p) U) := t
  by_cases e : π x = p
  · obtain ⟨V,i,hxV,s,hs⟩ := extend_section (p := p) (U := U) u x hx
    let W := V ⊓ avoids b
    let j : W ≤ V := inf_le_left
    have hw : A.vanishes (locus b D) (ρ A.R j s) :=
      fun y hy => (y.property.2 (locus_eq b D _ hy)).elim
    refine ⟨W,j.trans i,⟨hxV,show π x ≠ b from fun h => hp (e.symm.trans h)⟩,⟨ρ A.R j s,hw⟩,?_⟩
    change pull (sliceMap p).ringMap W (ρ A.R j s) = ρ O.R (pre_le (slice p) (j.trans i)) u
    rw [← pull_res,hs,rr]
  · let V := U ⊓ avoids p
    refine ⟨V,inf_le_left,⟨hx,e⟩,0,?_⟩
    rw [map_zero]
    change (0 : Coeff O.R (pre (slice p) V)) = ρ O.R (pre_le (slice p) inf_le_left) u
    apply O.ext
    intro y
    exact (show False from y.property.2 (show π (slice p y.val) = p from rfl)).elim

theorem off_zero (p : Base) : operator b D p ≫ away b D p = 0 := by
  ext U t
  exact restrict_zero (U := U.unop) p t.val

abbrev offRow (p : Base) := ShortComplex.mk _ _ (off_zero b D p)

theorem off_exact (hp : p ≠ b) : (offRow b D p).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ (regular_J b D p) (epi_away b D hp)
  apply (Transfer.exact_iff _).mpr
  intro U t ht x hx
  let s : Sec (J b D) U := t
  have hv : A.vanishes (locus b D) (W := U) s.val := s.property
  have he : pull (sliceMap p).ringMap U s.val = 0 := ht
  obtain ⟨V,i,hxV,d,hd⟩ := project_division _ ((vanishes_iff _).mp he) x hx
  have hw : A.vanishes (locus b D) d := by
    intro y hy
    have eq := congrArg (A.ev y) hd
    rw [map_mul,z_value,A.res,hv _ hy] at eq
    exact (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr fun h =>
      hp ((Subtype.ext h : π y.val = p).symm.trans (locus_eq b D _ hy)))
  exact ⟨V,i,hxV,⟨d,hw⟩,Subtype.ext hd⟩

def offIso (hp : p ≠ b) : reduction b D p ≅ along p O.unit :=
  CokernelProduct.quotientIso (off_exact b D hp)

end Oka.Grauert.ProjectiveFamily
