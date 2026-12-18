module

public import Oka.AnalyticSpaceCoordinatesAlgebra
public import Oka.AnalyticSpaceCoordinatesSubstitution
public import Oka.AnalyticSpaceProductReduced
public import Oka.SteinFactorAffine
public import Oka.NormalizePresentation

/-! The complex affine space on a finite index set and its coordinate germs. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Normalize AnalyticGerm AnalyticEvaluation SteinFactor Cartan


namespace Coordinates
variable {X Y Z W : AnalyticSpace}
variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
variable {A : Functions U} {B : Functions V}
variable {I : Type} [Fintype I]

scoped instance compact (I : Type) [Fintype I] : LocallyCompactSpace (affine I) :=
  isClosed_univ.locallyCompactSpace

abbrev space (I : Type) [Fintype I] := ofReduced (euclidean_atlas I)
abbrev point (p : I → ℂ) : affine I := ⟨p,trivial⟩
abbrev coord (i : I) : Coeff (space I).R ⊤ := (axes I i).choose

theorem model (p : affine I) : Param (O I) (range (Subtype.val : affine I → I → ℂ))
    Subtype.val point p := Normalize.param_of_presentation (euclidean I) (fun _ => rfl) p

abbrev axis (p : affine I) (i : I) : baseStalk (O I) p := global (O I).R p (coord i)

theorem rep_axis (p : affine I) (i : I) : Rep (O I) (axis p i) (fun w => w.val i) :=
  ⟨⊤,trivial,coord i,rfl,fun x => (axes I i).choose_spec x.val⟩

theorem axis_value (p : affine I) (i : I) :
    (space I).residue p (axis p i) = p.val i := (rep_axis p i).eval

theorem generate (p : affine I) (s : baseStalk (O I) p) :
    ∃ z : ℂ, s - scalar (euclidean_atlas I) p z ∈ Ideal.span
      (range (fun i => axis p i - scalar (euclidean_atlas I) p (p.val i))) := by
  obtain ⟨f,h⟩ := represents s
  obtain ⟨F,hF,t⟩ := ((model p).represent f).mp h.hol
  have k : VectorHol (O I) p (fun _ => p.val) := fun l => hol_const (euclidean_atlas I) (l p.val)
  exact ⟨F p.val,difference_mem (euclidean_atlas I) (u := fun _ => p.val)
    (v := Subtype.val) k rfl hF (fun i =>
      (rep_axis p i).sub (rep_const (euclidean_atlas I) (p.val i)))
      ((h.congr t).sub (rep_const (euclidean_atlas I) (F p.val)))⟩
end Coordinates
end Oka.Grauert.AnalyticSpace
