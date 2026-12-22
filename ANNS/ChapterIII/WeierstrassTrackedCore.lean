module

public import ANNS.ChapterIII.WeierstrassTrackedRestriction

/-! # Tracking the stack on a finite base subcomplex -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {E X ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] {n : ℕ}

theorem tracked_affine_core (T : Triangulation X ι) (s : Finset ι) (G : Fin n → ι → ℝ) :
    ∃ κ : Type, ∃ U : Triangulation (↥(core T s) × ℝ) κ,
      Tracked U (placeCore T s) ∧ ∀ {p q}, Shared U p q → Shared T p.1.val q.1.val ∧
        ∀ i, p.2 = level s (G i) (coords T s p.1.val) →
          q.2 = level s (G i) (coords T s q.1.val) := by
  have hc : IsClosedEmbedding (placeCore T s) :=
    (core_embedding T s).prodMap (Homeomorph.refl ℝ).isClosedEmbedding
  obtain ⟨κ,P,hp,hP⟩ := tracked_affine_signs (f := tests s G) (b := offsets s n)
    (locallyFinite_of_finite _)
  have hr : OnFaces P (range (placeCore T s)) := by
    refine ⟨hc.isClosed_range,?_⟩
    rintro u v huv ⟨p,rfl⟩
    exact place_mem (hP huv)
  obtain ⟨U,ht,hu⟩ := hp.restrict hc.isEmbedding hr
  refine ⟨κ,U,ht,?_⟩
  intro p q h
  have hv := hP (hu h)
  exact ⟨core_shared _ _ (fun i => (pos_tests hv i).1),fun i => (graph_test hv i).mp⟩

theorem tracked_core_stack {f : X → E} {T : Triangulation X ι} (hf : Tracked T f) (s : Finset ι)
    {g : Fin n → X → ℝ} (hg : ∀ i, Continuous (g i)) (hr : Tracks f g)
    (mg : ∀ x, Monotone (fun i => g i x)) (G : Fin n → ι → ℝ)
    (hG : ∀ j, Monotone (fun i => G i j))
    (he : ∀ x i k, g i x = g k x ↔ ∀ j, 0 < (T.homeomorph x).val j → G i j = G k j) :
    ∃ κ : Type, ∃ U : Triangulation (↥(core T s) × ℝ) κ,
      Tracked U (fun p => (f p.1.val,p.2)) ∧
      ∀ {p q}, Shared U p q → Shared T p.1.val q.1.val ∧
        ∀ i, p.2 = g i p.1.val → q.2 = g i q.1.val := by
  let H (i : Fin n) (x : core T s) := level s (G i) (coords T s x.val)
  have hh (i : Fin n) : Continuous (H i) :=
    (level s (G i)).continuous.comp (core_embedding T s).continuous
  have hm (x : core T s) : Monotone (fun i => H i x) :=
    level_mono hG _ _ (core_nonneg T s x)
  have eq (x : core T s) (i k : Fin n) : g i x.val = g k x.val ↔ H i x = H k x := by
    rw [he]
    unfold H
    rw [level_eq hG s _ (core_nonneg T s x)]
    refine ⟨fun h j hj => h _ hj,?_⟩
    intro h j hj
    have hj' : j ∈ s := by_contra fun hn => hj.ne' (x.property j hn)
    exact h ⟨j,hj'⟩ hj
  obtain ⟨e,et,ee,ev⟩ := tracked_move_levels (g := fun i (x : core T s) => g i x.val)
    (fun i => (hg i).comp continuous_subtypeVal) hh (fun x => mg x.val) hm eq
  have test (p : ↥(core T s) × ℝ) (i : Fin n) :
      (e p).2 = H i (e p).1 ↔ p.2 = g i p.1.val := by
    rw [ee]
    constructor
    · intro hp
      have hxy : e p = (p.1,H i p.1) := Prod.ext (ee p) hp
      exact congrArg Prod.snd (e.injective (hxy.trans (ev p.1 i).symm))
    intro hp
    exact congrArg Prod.snd ((congrArg e (show p = (p.1,g i p.1.val) from Prod.ext rfl hp)).trans
      (ev p.1 i))
  obtain ⟨κ,P,ht,hP⟩ := tracked_affine_core T s G
  refine ⟨κ,along e P,?_,?_⟩
  · intro D B _ _ _ _ _ d p hpc hd i
    let x := fun u => (p u).1.val
    have hx : Continuous x := continuous_subtypeVal.comp (continuous_fst.comp hpc)
    have ha : Known d (coords T s ∘ x) := hf.coords_known hx hd.fst s
    have ha' : ∀ j, Known d (fun u => H j (p u).1) :=
      fun j => ha.map (q := level s (G j)) (fun _ => (level s (G j)).analyticAt _)
    have hb : Known d (fun u => (e (p u)).2) :=
      et D B d (fun u => (p u).1) (fun u => (p u).2) (hr D B d x hx hd.fst) ha' hd.snd
    have hc : Known d (placeCore T s ∘ (e ∘ p)) := by
      change Known d (fun u => (coords T s (e (p u)).1.val,(e (p u)).2))
      simp_rw [ee]
      exact ha.pair hb
    exact ht D B d (e ∘ p) (e.continuous.comp hpc) hc i
  intro p q hpq
  obtain ⟨hs,hv⟩ := hP (p := e p) (q := e q) hpq
  rw [ee,ee] at hs
  exact ⟨hs,fun i hi => (test q i).mp (hv i ((test p i).mpr hi))⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
