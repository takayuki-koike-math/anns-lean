module

public import ANNS.ChapterIII.TautologicalFrame

/-! # ANNS III.2.14–15. The incidence projections and holomorphicity of the blow-down. -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open ANNS.Projective Atlas ProjectiveAtlas HolBundle Bundle
open scoped LinearAlgebra.Projectivization Bundle

namespace Tautological

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {p : ℙ ℂ E}

variable (b : E ≃L[ℂ] H (n+1))

abbrev Total := TotalSpace (H 1) (bundle b).V

abbrev structureAtlas : Atlas (Total b) := (bundle b).data.total

abbrev line (z : Total b) : ℙ ℂ E := z.proj

def beta (z : Total b) : E := (show Fiber z.proj from z.snd).val

theorem incident (z : Total b) : beta b z ∈ (line b z).submodule :=
  (show Fiber z.proj from z.snd).property

def insert (p : ℙ ℂ E) (v : E) (hv : v ∈ p.submodule) : Total b := ⟨p,(⟨v,hv⟩ : Fiber p)⟩

theorem ext {u v : Total b} (h : line b u = line b v) (k : beta b u = beta b v) : u = v := by
  rcases u with ⟨p,u⟩
  rcases v with ⟨q,v⟩
  change p = q at h
  subst q
  exact congrArg (fun w : Fiber p ↦ (⟨p,w⟩ : Total b)) (Subtype.ext k)

theorem projection : (structureAtlas b).Regular (atlas b) (line b) := (bundle b).data.projection

theorem coeff {e : Frame E n} {z : Total b} (h : line b z ∈ window e) (i : Fin 1) :
    (bundle b).data.coeff e z i = lead e (beta b z) := by
  rw [Presentation.coeff,(coordinates b).read_eq (i := e) h]
  rfl

theorem factor {e : Frame E n} {z : Total b} (h : line b z ∈ window e) :
    beta b z = lead e (beta b z) • normalized (lead e) (line b z) :=
  congrArg Subtype.val (expand e h z.snd).symm

theorem good_beta (z : Total b) : (structureAtlas b).Good (beta b) z := by
  obtain ⟨e,he⟩ := (coordinates b).cover z.proj
  have hc := good_pi.mp ((bundle b).data.coeff_good (i := e) (z := z) he) 0
  have hv := (good_normalized b e he).comp (projection b z)
  apply (hc.smul hv).congr
  filter_upwards [(projection b z).1.eventually ((window e).isOpen.eventually_mem he)] with y hy
  rw [coeff b (e := e) hy]
  exact (factor b (e := e) hy).symm

theorem continuous_beta : Continuous (beta b) :=
  continuous_iff_continuousAt.mpr fun z ↦ (good_beta b z).continuousAt

theorem regular_iff {A : Atlas X} {f : X → Total b} {x : X} :
    A.RegularAt (structureAtlas b) f x ↔
      A.RegularAt (atlas b) (line b ∘ f) x ∧ A.Good (beta b ∘ f) x := by
  constructor
  · exact fun h ↦ ⟨(projection b _).comp h,(good_beta b _).comp h⟩
  · rintro ⟨hp,hv⟩
    obtain ⟨e,he⟩ := (coordinates b).cover (f x).proj
    refine ((bundle b).data.regular_iff (i := e) he).mpr ⟨hp,good_pi.mpr ?_⟩
    intro i
    apply (hv.postcomp ((lead e).analyticAt _)).congr
    filter_upwards [hp.1.eventually ((window e).isOpen.eventually_mem he)] with y hy
    exact (coeff b (z := f y) (e := e) hy i).symm

end Tautological

end ANNS.ChapterIII.ComplexGeometry
