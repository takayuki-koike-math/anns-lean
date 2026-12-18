module

public import ANNS.ChapterIII.IdealInverseImage

/-! # ANNS III.2.164. Lifting analytic subsets along a closed complex embedding -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace IdealComparison

variable (J : DefiningIdeal R) (Z : Set J.base)

open QuotientCoherence

theorem support_span (g : Fin n → Sections R.space U)
    (hg : ∀ y (hy : y ∈ U), J.atPoint y = Ideal.span (Set.range fun k ↦ germAt R hy (g k)))
    (p : U) : p.val ∈ J.support ↔ ∀ i, R.value p (g i) = 0 := by
  have ht (i : Fin n) : g i ∈ J.onOpen U := (J.onOpen_iff _).mpr fun y ↦
    (hg y.val y.property).ge (Ideal.subset_span (Set.mem_range_self i))
  let t : Fin n → Sec J.asModule U := fun i ↦ ⟨g i,ht i⟩
  exact J.support_eqns t (J.spans_of_atPoint t fun y hy ↦ (hg y hy).le) p

theorem image_analytic (hJ : LocallyFinitelyGenerated J.asModule) (hZ : AnalyticSubset J.object Z) :
    AnalyticSubset R (J.j '' Z) := by
  intro p
  by_cases hp : p ∈ J.support
  · let y : J.base := ⟨p,hp⟩
    obtain ⟨D,hy,m,s,hs⟩ := hZ y
    obtain ⟨U,rfl⟩ := J.pre_surjective D
    obtain ⟨V,v,hv,n,f,g,hf,hg⟩ := local_presentation J hJ s (x := p) hy
    have i : J.pre V ≤ J.pre U := fun _ h ↦ v h
    have e (q : J.base) (hq : q.val ∈ V) (a : Fin m) :
        R.value (U := V) ⟨q.val,hq⟩ (f a) =
          J.object.value (U := J.pre U) ⟨q,v hq⟩ (s a) := by
      rw [← J.value_restrict (U := V) ⟨q,hq⟩,hf]
      exact value_res (R := J.object) i (s a) ⟨q,hq⟩
    refine ⟨V,hv,n+m,Fin.append g f,?_⟩
    rintro ⟨q,hq⟩
    constructor
    · rintro ⟨z,hz,rfl⟩ a
      refine Fin.addCases ?_ ?_ a
      · intro b
        rw [Fin.append_left]
        exact (support_span J g hg ⟨z.val,hq⟩).mp z.property b
      intro b
      rw [Fin.append_right]
      exact (e z hq b).trans ((hs ⟨z,v hq⟩).mp hz b)
    intro h
    have hq' := (support_span J g hg ⟨q,hq⟩).mpr fun a ↦ by
      simpa only [Fin.append_left] using h (Fin.castAdd m a)
    refine ⟨⟨q,hq'⟩,(hs ⟨⟨q,hq'⟩,v hq⟩).mpr fun a ↦ ?_,rfl⟩
    refine (e ⟨q,hq'⟩ hq a).symm.trans ?_
    simpa only [Fin.append_right] using h (Fin.natAdd n a)
  let V : Opens R.space := ⟨J.supportᶜ,J.closed.isOpen_compl⟩
  refine ⟨V,hp,1,fun _ ↦ 1,fun q ↦ ?_⟩
  constructor
  · rintro ⟨w,_,hw⟩
    exact (q.property (hw ▸ w.property)).elim
  intro h
  exact (one_ne_zero ((map_one (R.value q)).symm.trans (h 0))).elim

theorem coherentImage (hR : IsComplexSpace R) (hJ : LocallyFinitelyGenerated J.asModule)
    (hZ : AnalyticSubset J.object Z) : Coherent (imageModule J Z) :=
  (remark_2_164 J Z hR hJ (image_analytic J Z hJ hZ)).2.2

end IdealComparison

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
