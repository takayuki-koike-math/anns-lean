module

public import Oka.ForsterReducedChart

/-! Reduced coordinate sections on an open part and their action on germs in the original space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace StalkRing RegularSequence SteinFactor AnalyticGerm
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {d : ℕ} {U W : Opens X} {V : Opens (Coordinates.space I)}

variable {x : X}

def axisOn (f : OpenPart.space U ⟶ Coordinates.space I) (i : I) : Coeff X.A.R U :=
  ρ X.A.R (Open.up_top U) (pull f.hol.ringMap ⊤ (axes I i).choose)

theorem axisOn_val (f : OpenPart.space U ⟶ Coordinates.space I) (y : U) (i : I) :
    X.A.ev y (axisOn f i) = (f.base y).val i := by
  refine (X.A.res (Open.up_top U) y _).trans ?_
  exact (f.hol.ev (axes I i).choose ⟨y,trivial⟩).trans ((axes I i).choose_spec (f.base y))

theorem chart_rep_open (f : OpenPart.space U ⟶ Coordinates.space I) (h : x ∈ U)
    (e : Function.Surjective (f.stalkMap ⟨x,h⟩)) (l : x ∈ W) (a : Coeff X.A.R W) :
    ∃ g : (I → ℂ) → ℂ, AnalyticAt ℂ g (f.base ⟨x,h⟩).val ∧
      ∀ᶠ y in 𝓝 x, ∀ (hy : y ∈ U) (k : y ∈ W),
        X.A.ev ⟨y,k⟩ a = g (f.base ⟨y,hy⟩).val := by
  let p : U := ⟨x,h⟩
  let r := fromOpen X.A.R U p
  obtain ⟨g,hg,V,hv,s,hs,he⟩ := chart_rep f p e (r.symm (germ X.A.R l a))
  refine ⟨g,hg,?_⟩
  have u := (StalkRing.fromOpen_germ X.A.R U p hv s).symm.trans
    ((congrArg r hs).trans (r.apply_symm_apply _))
  obtain ⟨T,ht,i,j,k⟩ := StalkRing.common u
  filter_upwards [T.isOpen.mem_nhds ht] with y hy
  intro t w
  let z : U := ⟨y,t⟩
  have m := (Open.up_mem U z).mp (i hy)
  exact (X.A.res j ⟨y,hy⟩ a).symm.trans
    ((congrArg (X.A.ev ⟨y,hy⟩) k.symm).trans
      ((X.A.res i ⟨y,hy⟩ s).trans (he ⟨z,m⟩)))
end Oka.Grauert.Forster
