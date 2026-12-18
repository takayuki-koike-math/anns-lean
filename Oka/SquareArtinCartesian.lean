module

public import Oka.SquareTraceDefinition

/-! Properness of the second projection follows from the topological pullback condition. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
variable {R' : TopCat.Sheaf RingCat.{0} (TopCat.of X')}
variable {S' : TopCat.Sheaf RingCat.{0} (TopCat.of Y')}
variable {g : TopCat.of X' ⟶ TopCat.of Y'}
variable {h : TopCat.of X' ⟶ TopCat.of X} {k : TopCat.of Y' ⟶ TopCat.of Y}
variable {σ : Ringed.Arrow R S f} {τ : Ringed.Arrow R' S' g}
variable {η : Ringed.Arrow R' R h} {κ : Ringed.Arrow S' S k}
variable (sq : Commutes σ τ η κ)
variable (p : Y')

/-- The topological part of a fibre product, expressed in the ordinary product. -/
structure Cartesian (_ : Commutes σ τ η κ) : Prop where
  graph : Topology.IsEmbedding (fun z : X' => (h z,g z))
  points : ∀ (x : X) (p : Y'), f x = k p → ∃ z : X', h z = x ∧ g z = p

variable (t : Cartesian sq)

include t in
theorem cartesian_bijective : Function.Bijective (onFibre sq p) := by
  constructor
  · intro x y e
    apply Subtype.ext
    apply t.graph.injective
    exact Prod.ext (congrArg Subtype.val e)
      ((show g x.val = p from x.property).trans (show g y.val = p from y.property).symm)
  · intro x
    obtain ⟨z,a,b⟩ := t.points x.val p x.property
    exact ⟨⟨z,b⟩,Subtype.ext a⟩

include t in
theorem cartesian_closed [T2Space Y] :
    Topology.IsClosedEmbedding (fun z : X' => (h z,g z)) := by
  refine ⟨t.graph,?_⟩
  have e : Set.range (fun z : X' => (h z,g z)) =
      {w : X × Y' | f w.1 = k w.2} := by
    ext w
    constructor
    · rintro ⟨z,rfl⟩
      exact sq.square z
    · intro a
      obtain ⟨z,b,c⟩ := t.points w.1 w.2 a
      exact ⟨z,Prod.ext b c⟩
  rw [e]
  exact isClosed_eq (f.hom.continuous.comp continuous_fst) (k.hom.continuous.comp continuous_snd)

include t in
theorem cartesian_proper [T2Space Y] [T2Space Y'] [LocallyCompactSpace Y']
    (i : IsProperMap f) : IsProperMap g := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨g.hom.continuous,fun K hK => ?_⟩
  have a := (cartesian_closed sq t).isProperMap
  convert a.isCompact_preimage
    ((i.isCompact_preimage (hK.image k.hom.continuous)).prod hK) using 1
  ext z
  exact ⟨fun hz => ⟨⟨g z,hz,(sq.square z).symm⟩,hz⟩,fun hz => hz.2⟩
end Oka.Grauert.BaseSquare
