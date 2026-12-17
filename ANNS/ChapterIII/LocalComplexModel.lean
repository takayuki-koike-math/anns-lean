module

public import ANNS.ChapterIII.AtlasMorphism

/-! # ANNS III.2.1. The model on an open subset of a coordinate space, including dimension zero -/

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

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

def plain (n : ℕ) : Atlas (H n) where
  chart _ := ⟨n,OpenPartialHomeomorph.refl _⟩
  mem _ := mem_univ _
  transition _ _ _ hx _ := Chart.identity hx

def subchart (V : Opens (H n)) (p : V) : Chart V :=
  ⟨n,V.openPartialHomeomorphSubtypeCoe ⟨p⟩⟩

theorem mem_subchart (V : Opens (H n)) (p z : V) : z ∈ (subchart V p).e.source :=
  mem_univ z

def domain (V : Opens (H n)) : Atlas V where
  chart := subchart V
  mem p := mem_subchart V p p
  transition p _ _ hx _ := Chart.identity (a := subchart V p) hx

theorem subchart_symm (V : Opens (H n)) (p z : V) : (subchart V p).e.symm z.val = z :=
  (subchart V p).e.left_inv (mem_subchart V p z)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {u : H n → E} {V : Opens (H n)}

/-- Work with any ambient representative. Only its germ contributes. -/
theorem domain_iff {f : V → E} {p : V} (he : ∀ z : V, f z = u z.val) :
    (domain V).Good f p ↔ AnalyticAt ℂ u p.val := by
  let e := (subchart V p).e
  have h : f ∘ e.symm =ᶠ[𝓝 p.val] u := by
    filter_upwards [V.isOpen.mem_nhds p.property] with z hz
    exact (congrArg f (subchart_symm V p ⟨z,hz⟩)).trans (he ⟨z,hz⟩)
  change AnalyticAt ℂ (f ∘ e.symm) p.val ↔ _
  exact ⟨fun t ↦ t.congr h,fun t ↦ t.congr h.symm⟩

theorem domain_val (V : Opens (H n)) (p : V) : (domain V).Good Subtype.val p :=
  (domain_iff (u := id) (fun _ ↦ rfl)).mpr analyticAt_id

theorem domain_target_iff {F : X → V} :
    A.RegularAt (domain V) F x ↔ A.Good (fun z ↦ (F z).val) x := by
  refine ⟨fun h ↦ (domain_val V (F x)).comp h,fun h ↦ ?_⟩
  refine ⟨?_,h⟩
  have ht : Tendsto (subchart V (F x)).e.symm (𝓝 (F x).val) (𝓝 (F x)) :=
    (subchart V (F x)).e.tendsto_symm (mem_subchart V _ _)
  exact (ht.comp h.continuousAt).congr' (Eventually.of_forall fun z ↦ subchart_symm V _ (F z))

theorem domain_map_iff {W : Opens (H m)} {f : V → W} {u : H n → H m} (p : V)
    (he : ∀ z : V, (f z).val = u z.val) :
    (domain V).RegularAt (domain W) f p ↔ AnalyticAt ℂ u p.val := by
  rw [domain_target_iff,domain_iff he]

theorem plain_iff {p : H n} :
    (plain n).Good u p ↔ AnalyticAt ℂ u p := Iff.rfl

end Atlas

end ANNS.ChapterIII.ComplexGeometry
