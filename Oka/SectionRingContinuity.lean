module

public import Oka.SectionRingCharacter
public import Oka.SectionRingCompact

/-! Continuous scalar evaluations give a continuous map into a Stein space from a locally compact source. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SectionRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticSpace SteinFactor
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {d n : ℕ}

theorem continuous_iff {T : Type} [TopologicalSpace T] [WeaklyLocallyCompactSpace T]
    (H : IsStein Y.A) (f : T → Y) :
    Continuous f ↔ ∀ s : Obj Y, Continuous (fun x => eval (f x) s) := by
  constructor
  · exact fun h s => (eval_continuous s).comp h
  intro h
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨K,k,hx⟩ := exists_compact_mem_nhds x
  have q : IsCompact (closure (f '' K)) := by
    apply (relatively_compact_iff H _).mpr
    intro s
    obtain ⟨r,l⟩ := k.exists_bound_of_continuousOn (h s).continuousOn
    refine ⟨r,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact l p hp
  let L := closure (f '' K)
  let i : L → Obj Y → ℂ := fun y s => eval y.val s
  have _ : CompactSpace L := isCompact_iff_compactSpace.mp q
  have j : Topology.IsEmbedding i := by
    apply Topology.IsClosedEmbedding.toIsEmbedding
    apply Continuous.isClosedEmbedding
    · exact continuous_pi fun s => (eval_continuous s).comp continuous_subtypeVal
    exact fun _ _ e => Subtype.ext (eval_injective H (AlgHom.ext fun s => congrFun e s))
  let u : K → L := fun p => ⟨f p.val,subset_closure (Set.mem_image_of_mem f p.property)⟩
  have v : Continuous u :=
    j.continuous_iff.mpr (continuous_pi fun s => (h s).comp continuous_subtypeVal)
  exact (continuousOn_iff_continuous_domRestrict.mpr
    (show Continuous (K.domRestrict f) from continuous_subtypeVal.comp v)).continuousAt hx

theorem base_exists (H : IsStein Y.A) (a : Obj Y →ₐ[ℂ] Obj X) (k : RespectsPoints a) :
    ∃ f : TopCat.of X ⟶ TopCat.of Y, ∀ x : X, ∀ s : Obj Y, eval x (a s) = eval (f x) s := by
  choose f h using fun x => ((respects_iff H a).mp k x).exists
  have c : Continuous f := (continuous_iff H f).mpr fun s =>
    (show (fun x => eval (f x) s) = (fun x => eval x (a s)) from funext fun x =>
      (h x s).symm).symm ▸ eval_continuous (a s)
  exact ⟨TopCat.ofHom ⟨f,c⟩,h⟩
end Oka.Grauert.AnalyticSpace.SectionRing
