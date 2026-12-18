module

public import Oka.AnalyticSpacePatchThickening

/-! Gluing nonreduced local products to an analytic space, characterized by equality of morphisms on overlaps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartesian


namespace ProductPatch
variable {W X Y Z : AnalyticSpace}
variable {C D E : ProductPatch X Z} {P Q : Opens (X × Z)}
variable {i j : X × Z}

def space (X Z : AnalyticSpace) : AnalyticSpace where
  carrier := X × Z
  A := functions X Z
  atlas := Cartesian.atlas X.atlas Z.atlas
  R := sheaf X Z
  T := thick X Z
  scalars := scalars X Z
  presented := presented X Z
  coherent := coherent X Z

def inclusion (i : X × Z) : (chart i).source ⟶ space X Z :=
  ⟨(chart i).base,hol (chart i),chartLift i,linear i⟩

theorem immersion (i : X × Z) : OpenImmersion (inclusion i) :=
  ⟨(chart i).embedding,(openChart i).stalk_bijective⟩

theorem covers (p : space X Z) : ∃ i : X × Z, p ∈ Set.range (inclusion i).base :=
  ⟨p,chart_mem (X := X) (Z := Z) p⟩

variable {T : AnalyticSpace} {f : T ⟶ (chart i).source} {g : T ⟶ (chart j).source}

theorem eq_of_related (h : Related f g) :
    f ≫ inclusion i = g ≫ inclusion j := by
  refine Hom.ext (fun t => h.point t) ?_
  intro t P u v s
  exact (comp_stalk f (inclusion i) t _).trans
    ((congrArg (f.stalkMap t) (pullAt_germ (inclusion i).lift _ u s)).trans
      ((pieces_match s i j f g h t u v).trans
        ((congrArg (g.stalkMap t) (pullAt_germ (inclusion j).lift _ v s)).symm.trans
          (comp_stalk g (inclusion j) t _).symm)))

theorem related_of_eq (h : f ≫ inclusion i = g ≫ inclusion j) : Related f g := by
  obtain ⟨k,p,q⟩ := (chart j).exists_lift (f ≫ (chart i).fst) (f ≫ (chart i).snd)
    (fun t => ⟨g.base t,(base_apply h t).symm⟩)
  have e : Related f k := ⟨p.symm,q.symm⟩
  have := (immersion j).mono
  have b : k = g := (cancel_mono (inclusion j)).mp ((eq_of_related e).symm.trans h)
  exact b ▸ e
end ProductPatch
end Oka.Grauert.AnalyticSpace
