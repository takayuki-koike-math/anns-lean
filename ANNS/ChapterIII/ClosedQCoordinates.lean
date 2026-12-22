module

public import ANNS.ChapterIII.QConvexReduction
public import ANNS.ChapterIII.ReducedPull
public import ANNS.ChapterIII.ClosedUniversal

/-! # ANNS III.2.152. Extending the embedded coordinates across an arbitrary closed immersion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity.Restriction

open ANNS.ChapterII.Ringed ComplexGeometry ComplexGeometry.AnalyticGeometry
open Plurisubharmonic Plurisubharmonic.Space ComplexTangent Set Filter
open Potentials Oka.Stein Oka.Transfer Oka.Grauert
open scoped Topology ContDiff
variable {R T : LocRingSpC} {a : IsComplexSpace R} {b : IsComplexSpace T}
    {x : R.space} {i : R ⟶ T} {U : Opens R.space} {V : Opens T.space}

/-- A reduced coordinate has an actual local representative before reduction. -/
theorem coordinate (d : Space.Patch (base a) x) (j : Fin d.dim) :
    ∃ W : Opens R.space, x ∈ W ∧ ∃ s : Sections R.space W,
      ∀ y : W, R.value (U := W) y s = d.j y.val j := by
  obtain ⟨t,e⟩ := d.pres.pull ⊤ (fun w => w j)
    (fun _ _ => (ContinuousLinearMap.proj j : H d.dim →L[ℂ] ℂ).analyticAt _)
  let Z := Open.up d.base ⊤
  obtain ⟨W,k,l,s,r⟩ := (Reduction.nil R).local_lifts Z t x (Open.up_top _ d.mem)
  refine ⟨W,l,s,fun y => ?_⟩
  have u : y.val ∈ d.base := Open.up_le d.base (k y.property)
  have w := (ThickModel.value_eq (R := R) y s a).symm
  apply w.trans
  have eq : ringPart (A := base a) (R := structureSheaf R) (ThickModel.projection R) W s =
      ρ (base a).R k t := r
  rw [eq,(base a).res]
  exact e ⟨⟨y.val,u⟩,trivial⟩

/-- A section in the original structure sheaf is a function of local coordinates
    after passing to its values. -/
theorem express (d : Space.Patch (base a) x) (s : Sections R.space U) (h : x ∈ U) :
    ∃ g : H d.dim → ℂ, AnalyticAt ℂ g (d.j x) ∧
      ∀ᶠ y in 𝓝 x, ∀ t : y ∈ U, R.value (U := U) ⟨y,t⟩ s = g (d.j y) := by
  let W := Open.down d.base U
  have k : Open.up d.base W ≤ U := by
    rintro y ⟨p,hp,rfl⟩
    exact hp
  let t := ringPart (A := base a) (R := structureSheaf R)
    (ThickModel.projection R) U s
  obtain ⟨g,b,e⟩ := d.pres.localRep ⟨x,d.mem⟩ W h (ρ (base a).R k t)
  refine ⟨g,b,?_⟩
  have c := d.base.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq (⟨x,d.mem⟩ : d.base)
  change Filter.map Subtype.val (𝓝 (⟨x,d.mem⟩ : d.base)) = 𝓝 x at c
  rw [← c]
  apply e.mono
  intro y hy j
  let z : Open.up d.base W := ⟨y.val,⟨y,j,rfl⟩⟩
  exact (ThickModel.value_eq (R := R) (U := U) ⟨y.val,j⟩ s a).symm.trans
    (((base a).res k z t).symm.trans (hy j))

theorem lift_section (p : ClosedEmbedding.Presentation i) (s : Sections R.space U)
    (h : x ∈ U) :
    ∃ W : Opens T.space, i.val.base x ∈ W ∧ ∃ t : Sections T.space W,
      ∀ y : (Opens.map i.val.base).obj W, ∀ j : y.val ∈ U,
        R.value (U := U) ⟨y.val,j⟩ s = T.value (U := W) ⟨i.val.base y.val,y.property⟩ t := by
  obtain ⟨Z,o,j⟩ := p.closed.isInducing.isOpen_iff.mp U.isOpen
  let P : Opens T.space := ⟨Z,o⟩
  have e : (Opens.map i.val.base).obj P = U := SetLike.ext' j
  subst U
  obtain ⟨W,k,l,t,r⟩ := p.lifts P s (i.val.base x) h
  refine ⟨W,l,t,fun y _ => ?_⟩
  have w := (R.value_res ((Opens.map i.val.base).monotone k) s y).symm
  exact w.trans ((congrArg (R.value (U := (Opens.map i.val.base).obj W) y) r.symm).trans
    (LocRingSpC.remark_3_95 i y t))

end ANNS.ChapterIII.QConvexity.Restriction
