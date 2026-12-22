module

public import ANNS.ChapterIII.BasisOrbitSpace
public import ANNS.ChapterIII.StrictProductPair
public import ANNS.ChapterIII.OpenMapDomain

/-! # Finite analytic powers, including the empty product. -/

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
open Resolution.StrictBlowup ANNS.ChapterIII.ComplexGeometry.Atlas

variable {n : ℕ}

/-- A power with holomorphic projections and its product topology.
The universal property includes nonreduced test spaces. -/
structure Power (I : Type) (R : LocRingSpC) where
  obj : LocRingSpC
  complex : IsComplexSpace obj
  reduced : Reduced obj
  coord : I → (obj ⟶ R)
  chart : obj.space ≃ₜ (I → R.space)
  value : ∀ x i, chart x i = (coord i).val.base x
  universal : ∀ {S : LocRingSpC}, IsComplexSpace S → ∀ f : I → (S ⟶ R),
    ∃! p : S ⟶ obj, ∀ i, p ≫ coord i = f i

def Power.zero (R : LocRingSpC) : Power (Fin 0) R := by
  let W : Opens (H 0) := ⊤
  let p : W := ⟨0,trivial⟩
  let u : (↥W) ≃ₜ (Fin 0 → R.space) := {
    toFun := fun _ => Fin.elim0
    invFun := fun _ => p
    left_inv := fun _ => Subtype.ext (funext fun i => Fin.elim0 i)
    right_inv := fun _ => funext fun i => Fin.elim0 i
    continuous_toFun := continuous_const
    continuous_invFun := continuous_const }
  refine ⟨model W,OkaSpace.euclidean W,OkaSpace.euclidean_reduced W,Fin.elim0,u,
    fun _ i => Fin.elim0 i,?_⟩
  intro T t f
  obtain ⟨g,_,h⟩ := Resolution.StrictBlowup.Descent.exists_tuple (Δ:=W) t
    Fin.elim0 (fun _ => trivial)
  exact ⟨g,fun i => Fin.elim0 i,fun q _ => h q (fun i => Fin.elim0 i)⟩
end Configuration
end ANNS.ChapterIII.SteinCover.Basis
