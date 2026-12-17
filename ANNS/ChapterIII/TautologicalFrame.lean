module

public import ANNS.ChapterIII.TautologicalBundle
public import ANNS.ChapterIII.HolomorphicFrame

/-! # ANNS III.2.14. Nonvanishing sections Z/Zʲ and their nowhere-zero change of frame. -/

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

theorem good_iff {f : ∀ p : ℙ ℂ E, Fiber p} {e : Frame E n} (hp : p ∈ window e) :
    (bundle b).data.Good f p ↔ (atlas b).Good (fun q ↦ lead e (f q).val) p := by
  refine ((coordinates b).good_iff (i := e) hp).trans ?_
  exact ⟨fun h ↦ good_pi.mp h 0, fun h ↦ good_pi.mpr fun _ ↦ h⟩

theorem good_generator {e : Frame E n} (hp : p ∈ window e) :
    (bundle b).data.Good (generator e) p := by
  apply (good_iff b hp).mpr
  exact (good_const 1).congr (((window e).isOpen.eventually_mem hp).mono fun q hq ↦
    (normalized_coordinate (lead e) q hq).symm)

theorem section_generator (e : Frame E n) :
    (bundle b).data.IsSection (window e) (fun q ↦ generator e q.val) := by
  apply ((bundle b).data.section_iff _).mpr
  intro p hp
  apply Atlas.RegularAt.congr (good_generator b (e := e) hp)
  filter_upwards [(window e).isOpen.eventually_mem hp] with z hz
  change z ∈ window e at hz
  rw [Presentation.extend,dite_eq_left hz]

theorem frame_generator (e : Frame E n) (q : window e) :
    ((bundle b).data.localFrame e).basis q 0 = generator e q.val := by
  change (bundle b).data.write e q.val (Pi.basisFun ℂ (Fin 1) 0) = _
  rw [(coordinates b).write_eq (i := e) q.property]
  change write e q.val _ = _
  simp [write_apply]

theorem generator_change {e d : Frame E n} (hp : p ∈ window d) :
    generator e p = lead d (generator e p).val • generator d p :=
  (expand d hp _).symm

theorem transition {e d : Frame E n} (he : p ∈ window e) (hd : p ∈ window d) :
    ((bundle b).data.transition d e p).val 0 0 = lead d (generator e p).val := by
  have h := (bundle b).data.transition_apply (i := d) (j := e) hd he (Pi.single 0 1)
  rw [(coordinates b).write_eq (i := e) he,(coordinates b).read_eq (i := d) hd] at h
  simpa [read_apply,write_apply,coordinates] using congrFun h 0

theorem transition_mk {e d : Frame E n} {v : E} (hv : v ≠ 0)
    (he : lead e v ≠ 0) (hd : lead d v ≠ 0) :
    ((bundle b).data.transition d e (Projectivization.mk ℂ v hv)).val 0 0 =
      lead d v / lead e v := by
  rw [transition b ((mem_chartDomain_mk _ _ _).mpr he) ((mem_chartDomain_mk _ _ _).mpr hd)]
  change lead d ((lead e v)⁻¹ • v) = _
  rw [map_smul,smul_eq_mul,div_eq_inv_mul]

end Tautological

end ANNS.ChapterIII.ComplexGeometry
