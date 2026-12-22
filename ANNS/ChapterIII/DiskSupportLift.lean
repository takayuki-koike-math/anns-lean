module

public import ANNS.ChapterIII.DiskEmbeddingCoordinates

/-! # ANNS III.2.88. Lifting coordinate tests through the defining ideal using a reduced source. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.DiskExtension

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6100
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Plurisubharmonic Set Filter Function
open scoped Topology ContDiff Classical
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open AnalyticGeometry AnalyticGeometry.Potentials
open Plurisubharmonic.Space
variable {m n : ℕ} {D : Opens (H m)} {V : Opens (H n)}
    {R : LocRingSpC} {J : DefiningIdeal (model V)}
    {w : J.object.space → WithBot ℝ} {f : H n → WithBot ℝ} {x : H n} {p : J.object.space}

theorem vanish_support (J : DefiningIdeal (model V)) (φ : model D ⟶ model V)
    (h : ∀ z : D, φ.val.base z ∈ J.support) : J.Vanishes φ := by
  intro U s hs
  apply ReducedFunctions.ext (example_2_31_i (example_2_3_domain D))
    (Components.manifold_reduced (example_2_3_domain D))
  intro z
  rw [map_zero]
  exact (LocRingSpC.remark_3_95 φ z s).trans
    (J.mem_support_iff.mp (h z.val) U z.property s hs)

theorem lift_coord {g : H m → H n} (hg : AnalyticOnNhd ℂ g D)
    (hm : MapsTo g D (Euclidean.ambient J.support)) :
    ∃ φ : model D ⟶ J.object, ∀ z : D, coord J (φ.val.base z) = g z.val := by
  have hs (z : D) : ∃ p : V, p ∈ J.support ∧ p.val = g z.val := hm z.property
  choose s hs he using hs
  have hr : (Atlas.domain D).Regular (Atlas.domain V) s :=
    fun z => (Atlas.domain_map_iff (u := g) z he).mpr (hg _ z.property)
  let φ := Atlas.morphism hr
  have hv := vanish_support J (D := D) φ hs
  refine ⟨J.lift φ hv,fun z => ?_⟩
  exact (congrArg (fun t : V => t.val) (J.lift_base φ hv z)).trans (he z)

theorem domain_psh {a : D → WithBot ℝ} {u : H m → WithBot ℝ}
    (ha : (Atlas.domain D).PshOn a univ) (he : ∀ z : D, a z = u z.val) :
    Psh D u := by
  apply locality
  intro y hy
  let z : D := ⟨y,hy⟩
  obtain ⟨U,ho,hz,hp⟩ := ha z trivial
  change Set (H m) at U
  change Psh U (a ∘ (Atlas.subchart D z).e.symm) at hp
  refine ⟨U ∩ D,ho.inter D.isOpen,⟨hz,hy⟩,?_⟩
  apply (hp.mono inter_subset_left).congr (ho.inter D.isOpen)
  intro t ht
  exact (congrArg a (Atlas.subchart_symm D z ⟨t,ht.2⟩)).trans (he ⟨t,ht.2⟩)

theorem pull_coord (hu : UpperSemicontinuous w) (hd : DiskTest J.object w)
    {g : H m → H n} (hg : AnalyticOnNhd ℂ g D)
    (hm : MapsTo g D (Euclidean.ambient J.support)) : Psh D (readCoord J w ∘ g) := by
  obtain ⟨φ,hφ⟩ := lift_coord hg hm
  have hp := Atlas.psh_of_disks (A := Atlas.domain D)
    (hu.comp φ.val.base.hom.continuous) (hd.comp φ)
  apply domain_psh hp
  intro z
  rw [comp_apply,comp_apply,← hφ z,read_coord]

end ANNS.ChapterIII.DiskExtension
