module

public import Oka.AtlasIdeal
public import Oka.CoherentMaps
public import Oka.GrauertDegreeZero

/-! Functions vanishing on the image as the kernel of the map to the direct image of a quotient. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Remmert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {E : Set X}



abbrev QuotientSheaf (A : Functions X) (E : Set X) :=
  cokernel (A.ideal E).ι

abbrev quotientMap (A : Functions X) (E : Set X) : A.unit ⟶ QuotientSheaf A E :=
  cokernel.π (A.ideal E).ι

theorem quotient_coherent [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (a : Atlas A) (h : AnalyticSubset A E) : Coherent A.R (QuotientSheaf A E) :=
  cokernel_coherent _ (a.ideal_finite h) a.coherent

theorem quotient_zero_iff (E : Set X) {V : Opens X} (a : Coeff A.R V) :
    action (quotientMap A E) V a = 0 ↔ A.vanishes E a := by
  constructor
  · intro ha x hx
    obtain ⟨T,k,ht,b,hb⟩ := coker_exact (A.ideal E).ι ha x x.property
    have he : b.val = ρ A.R k a := hb
    have hv : A.vanishes E b.val := b.property
    rw [← A.res k (⟨x.val,ht⟩ : T) a,← he]
    exact hv _ hx
  · intro ha
    let b : Sec (A.vanishingIdeal E) V := ⟨a,ha⟩
    exact action_null (cokernel.condition (A.ideal E).ι) b

variable (g : Map A B f)

def imageMap (E : Set X) : B.unit ⟶ push g.ringMap (QuotientSheaf A E) :=
  pullUnit g ≫ (direct g.ringMap).map (quotientMap A E)

theorem image_zero_iff (E : Set X) (V : Opens Y) (a : Coeff B.R V) :
    action (imageMap g E) V a = 0 ↔ B.vanishes (f '' E) a := by
  change action (quotientMap A E) (pre f V) (pull g.ringMap V a) = 0 ↔ _
  rw [quotient_zero_iff]
  constructor
  · rintro h ⟨_,hy⟩ ⟨x,hx,rfl⟩
    exact (g.ev a ⟨x,hy⟩).symm.trans (h _ hx)
  · intro h x hx
    exact (g.ev a x).trans (h _ ⟨x,hx,rfl⟩)

theorem ideal_finite_of_push (E : Set X)
    (h : Coherent B.R (push g.ringMap (QuotientSheaf A E))) :
    (B.vanishingIdeal (f '' E)).IsFiniteType := by
  let w := imageMap g E
  apply finite_of_annihilator h (action w ⊤ (1 : Coeff B.R ⊤))
  intro V a
  rw [← action_res,← map_smul]
  have he : a • rst B.unit (le_top : V ≤ ⊤) (1 : Coeff B.R ⊤) = (show Sec B.unit V from a) := by
    change a * ρ B.R (le_top : V ≤ ⊤) 1 = a
    rw [map_one,mul_one]
  rw [he]
  exact image_zero_iff g E V a

end Oka.Grauert.Remmert
