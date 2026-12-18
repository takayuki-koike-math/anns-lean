module

public import Oka.ClosedQuotientGenerators
public import Oka.ClosedQuotientNilpotence
public import Oka.SubspaceInclusion
public import Oka.SubspaceAtlas

/-! The closed analytic subspace cut out by an arbitrary locally generated family, retaining nilpotents. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing IdealFamily Restriction
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (F : ∀ y : Y, Ideal (stalk S y))
variable {U V W : Opens Y} {y : Y} {E : Set Y}
variable {P Q L : Opens E} {p : E} {I J : Type}
variable (b : Atlas B) (h : IdealFamily.Local F)

/-- The closed analytic space defined by the given ideal family. -/
def thick : Thickening (sheaf D F (zeros F)) (B.induced (zeros F)) where
  π := reduction D F (lower D F b)
  comm := comm D F
  onto := fun a _ hp => reduce_onto D F (lower D F b) a hp
  finite := finite D F (lower D F b) (IdealFamily.analytic D b (h.analytic D b))
  nil := by
    intro p
    obtain ⟨P,hp,k⟩ := local_nil D F b h p
    exact ⟨P,hp,_,k⟩

def inclusionLift : Layers.Lift (thick D F b h) D (holomorphic B (zeros F)) where
  σ := projection D F (zeros F)
  square _ a := reduction_project D F (lower D F b) a

abbrev constants (c : ℂ →+* Coeff S ⊤) (E : Set Y) :
    ℂ →+* Coeff (sheaf D F E) ⊤ :=
  (project D F E ⊤).comp c

theorem constants_apply (c : ℂ →+* Coeff S ⊤) (E : Set Y) (a : ℂ) :
    constants D F c E a = project D F E ⊤ (c a) := rfl

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

include D b h in
theorem atlas : Atlas (B.induced (zeros F)) :=
  Restriction.atlas b (local_of_closed (h.analytic D b))
end Oka.Grauert.ClosedQuotient
