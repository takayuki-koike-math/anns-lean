module

public import Oka.AnalyticSpaceImageIdeal

/-! The ideal of a proper image on a stalk is the intersection of the kernels over the entire fibre, including the empty fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart StalkModule


namespace ProperImage
variable {W X Y Z : AnalyticSpace}
variable (f : X ⟶ Y) {y : Y} {U V : Opens Y}

theorem vanishing_near_fibre (h : IsProperMap f.base) (p : y ∈ U)
    (s : Coeff X.R (pre f.base U))
    (k : ∀ (x : X) (e : f.base x = y),
      StalkRing.germ X.R (show x ∈ pre f.base U from show f.base x ∈ U from e.symm ▸ p) s = 0) :
    ∃ (V : Opens Y) (i : V ≤ U), y ∈ V ∧ ρ X.R (pre_le f.base i) s = 0 := by
  choose D hd i l using fun x : Fiber f.base y => StalkRing.vanishes (k x.val x.property)
  obtain ⟨V,hv,t⟩ := neighbourhood (p := y) (D := iSup D) h
    (fun x => (le_iSup D x) (hd x))
  refine ⟨V ⊓ U,inf_le_right,⟨hv,p⟩,GermFamily.germ_ext fun z => ?_⟩
  have hz : z.val ∈ pre f.base V := z.property.1
  obtain ⟨x,hx⟩ := Opens.mem_iSup.mp (t hz)
  rw [StalkRing.restrict,← StalkRing.restrict X.R (i x) hx,l,map_zero,map_zero]

theorem to_kernel (x : X) :
    equations f (f.base x) ≤ RingHom.ker (f.stalkMap x) := by
  intro r hr
  obtain ⟨U,_,p,s,rfl⟩ := StalkRing.repr r (show f.base x ∈ (⊤ : Opens Y) from trivial)
  obtain ⟨V,i,hv,t⟩ := vanishes f p s hr
  rw [RingHom.mem_ker,← StalkRing.restrict Y.R i hv]
  exact (pullAt_germ f.lift x hv _).trans ((congrArg (StalkRing.germ X.R
    (show x ∈ pre f.base V from hv)) t).trans (map_zero _))

theorem over (h : IsProperMap f.base) (r : Y.LocalRing y) :
    r ∈ equations f y ↔ ∀ (x : X) (e : f.base x = y), f.atPoint x e r = 0 := by
  constructor
  · intro t x e
    subst y
    exact to_kernel f x t
  intro k
  obtain ⟨U,_,p,s,rfl⟩ := StalkRing.repr r (show y ∈ (⊤ : Opens Y) from trivial)
  obtain ⟨V,i,hv,t⟩ := vanishing_near_fibre f h p (pull f.lift.σ U s)
    (fun x e => (pullAt_germ f.lift x (e.symm ▸ p) s).symm.trans
      ((at_germ f x e p s).symm.trans (k x e)))
  exact (mem_iff f p s).mpr ⟨V,i,hv,(pull_res f.lift.σ i s).symm.trans t⟩

theorem intersection (h : IsProperMap f.base) (y : Y) :
    (ideal f h).ideal y = ⨅ (x : X) (e : f.base x = y), RingHom.ker (f.atPoint x e) := by
  ext r
  exact (over f h r).trans (by simp only [Ideal.mem_iInf,RingHom.mem_ker])

theorem locus (h : IsProperMap f.base) : (ideal f h).locus = Set.range f.base := by
  ext y
  constructor
  · intro p
    by_contra q
    apply p
    refine top_unique fun r _ => (over f h r).mpr fun x e => ?_
    exact (q ⟨x,e⟩).elim
  rintro ⟨x,rfl⟩
  exact (ideal f h).lands f (to_kernel f) x
end ProperImage
end Oka.Grauert.AnalyticSpace
