module

public import ANNS.ChapterIII.BasisOrbitSeparation

/-! # The concrete quotient by the relabeling relation. -/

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
variable {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W] {V : Opens (I → Z)}
    {m : V → W} {G : Subgroup (Equiv.Perm I)}

def relation (G : Subgroup (Equiv.Perm I)) (V : Opens (I → Z)) : Setoid V where
  r x y := ∃ π ∈ G, x.val ∘ π = y.val
  iseqv := by
    constructor
    · exact fun _ => ⟨1,G.one_mem,rfl⟩
    · rintro x y ⟨π,hπ,he⟩
      refine ⟨π.symm,G.inv_mem hπ,?_⟩
      rw [← he,Function.comp_assoc,π.self_comp_symm,comp_id]
    rintro x y z ⟨π,hπ,e⟩ ⟨σ,hσ,f⟩
    exact ⟨π*σ,G.mul_mem hπ hσ,(congrArg (fun u => u ∘ σ) e).trans f⟩

abbrev Orbit (G : Subgroup (Equiv.Perm I)) (V : Opens (I → Z)) := Quotient (relation G V)
def forget (G : Subgroup (Equiv.Perm I)) (x : V) : Orbit G V := Quotient.mk _ x

theorem topology (G : Subgroup (Equiv.Perm I)) (V : Opens (I → Z)) :
    IsQuotientMap (forget (V:=V) G) :=
  isQuotientMap_quotient_mk' (s:=relation G V)

def Stable (G : Subgroup (Equiv.Perm I)) (V : Opens (I → Z)) : Prop :=
  ∀ π ∈ G, ∀ z ∈ V, z ∘ π ∈ V

theorem Stable.relabel (a : Stable G V) : Relabel G V (forget G) where
  stable := a
  orbit _ _ := Quotient.eq

theorem Stable.local_homeo [Finite I] [T2Space Z] (a : Stable G V) (hf : Free G V) :
    IsLocalHomeomorph (forget (V:=V) G) :=
  a.relabel.local_homeo hf (topology G V).continuous
    (a.relabel.open_quotient (topology G V))

end Configuration
end ANNS.ChapterIII.SteinCover.Basis
