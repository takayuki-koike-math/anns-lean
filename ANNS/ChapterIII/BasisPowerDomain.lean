module

public import ANNS.ChapterIII.BasisPowerAll

/-! # Ordered configuration domains and the coordinate morphisms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4700

open Set Filter Function Metric Topology TopologicalSpace
open scoped Classical Topology ContDiff
namespace ANNS.ChapterIII.SteinCover.Basis

open ComplexTangent
variable {X : Type} [TopologicalSpace X] {ρ : X → ℝ} {x : X}
    {K : Set X} {a : ℝ}

open ComplexGeometry Bumping.Support Oka.Stein Oka.Grauert Oka.Transfer
variable {J : Type}
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open AnalyticGeometry AnalyticGeometry.Bump Coherence
open ANNS.ChapterIII.SectionTopology
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {R : LocRingSpC} {D : J → Opens R.space}

open ANNS.ChapterIII.Bumping
local notation "Y" => R.space.toTopCat

open LocRingSpC Reduction
attribute [local instance] OpenLift.incl_open




variable {I L : Type} {T S : LocRingSpC} {f : R ⟶ T} {g : R ⟶ S}
    {F : I → Opens R.space}


namespace Configuration
variable {V : Opens (I → R.space)} {G : Subgroup (Equiv.Perm I)}

namespace Power
variable (P : Power I R) (V : Opens (I → R.space))

def window : Opens P.obj.space := ⟨P.chart ⁻¹' V,V.isOpen.preimage P.chart.continuous⟩

abbrev domain := P.obj.restrict (P.window V)
abbrev proj (i : I) : P.domain V ⟶ R :=
  inclusion P.obj (P.window V) ≫ P.coord i

theorem domain_complex : IsComplexSpace (P.domain V) :=
  Contraction.open_complex P.complex _

theorem domain_reduced : Reduced (P.domain V) :=
  ReducedFunctions.reduced_open (inclusion P.obj (P.window V)) P.reduced

def view : (P.domain V).space ≃ₜ V :=
  P.chart.subtype (p:=fun x => x ∈ P.window V) (q:=fun y => y ∈ V) fun _ => Iff.rfl

theorem eval (x : (P.domain V).space) (i : I) :
    (P.view V x).val i = (P.proj V i).val.base x := P.value x.val i

end Power
end Configuration
end ANNS.ChapterIII.SteinCover.Basis
