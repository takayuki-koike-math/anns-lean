module

public import Oka.HolomorphicDirect
public import Oka.LocalJets
public import Oka.PolydiscCriterion

/-! Proper holomorphic maps of ordinary complex manifolds. The results for compact sources over a point, isolated support and parameters are unconditional. The full relative statement still needs a normal expansion estimate. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {d : ℕ} [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℂ,Fin d → ℂ) ∞ X]
variable {D : Opens X} [T2Space X] [SecondCountableTopology D]
variable {M : SheafOfModules.{0} (structureSheaf (E := Fin d → ℂ) D)}


/-- Every coherent module on a compact complex manifold, in every degree. -/
theorem compact_coherent [CompactSpace D] (hM : Coherent _ M) (q : ℕ) :
    Coherent (structureSheaf (E := Fin 0 → ℂ) Point)
      (((direct (projection D).ringMap).rightDerived q).obj M) := by
  let _ : Nonempty Point := ⟨⟨0,trivial⟩⟩
  exact Blocks.coherent (Montel.smooth D) (projection D) (manifold_atlas (d := d) D)
    manifold_calculus hM q

section
variable {n : ℕ} [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ,Fin n → ℂ) ∞ Y]
variable [T2Space Y] {T : Opens Y}
variable {u : D → T} (hu : ContMDiff 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin n → ℂ) ∞ u)
variable (hf : IsProperMap u) (hM : Coherent _ M)

include hf hM in
theorem manifold_isolated (h : ∀ p : T, ∃ U : Opens T, p ∈ U ∧
    ZeroOn M (pre (TopCat.ofHom ⟨u,hu.continuous⟩) (U ⊓ ⟨{p}ᶜ,isClosed_singleton.isOpen_compl⟩)))
    (q : ℕ) : Coherent _ (manifoldImage hu q M) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) T
  exact proper_isolated (manifoldMap hu) (Montel.smooth D) (manifold_atlas (d := d) D)
    (manifold_atlas T) hf hM h q

include hf hM in
theorem manifold_supported {Z : Set T} (hz : Z.Finite)
    (hm : ZeroOn M (pre (TopCat.ofHom ⟨u,hu.continuous⟩) ⟨Zᶜ,hz.isClosed.isOpen_compl⟩))
    (q : ℕ) : Coherent _ (manifoldImage hu q M) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  exact proper_over_finite_set (manifoldMap hu) (Montel.smooth D) (manifold_atlas (d := d) D)
    (manifold_atlas T) manifold_calculus hf hM hz hm q

include hf hM in
theorem manifold_jets {I : Type} [Fintype I] (s : I → (manifold (Fin n → ℂ) T).Global)
    (hs : {y | ∀ i, (manifold (Fin n → ℂ) T).val (s i) y = 0}.Finite) (q k : ℕ) :
    Coherent _ (manifoldImage hu q (Cuts.jet M (pulled (manifoldMap hu) s) k)) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  exact proper_jets (manifoldMap hu) (Montel.smooth D) (manifold_atlas (d := d) D)
    (manifold_atlas T) manifold_calculus hf hM s hs k q

include hf hM in
theorem manifold_parameter (s : (manifold (Fin n → ℂ) T).Global)
    (hs : {y | (manifold (Fin n → ℂ) T).val s y = 0}.Finite) (q k : ℕ) :
    Coherent _ (Cuts.quotient (manifoldImage hu q M) (s^k)) ∧
    Coherent _ (Cuts.torsion (manifoldImage hu q M) (s^k)) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  exact proper_parameter (manifoldMap hu) (Montel.smooth D) (manifold_atlas (d := d) D)
    (manifold_atlas T) manifold_calculus hf hM s hs q k

include hf hM in
theorem manifold_of_normal [SecondCountableTopology T]
    (h : ∀ y : T, ∀ C : PairCover (manifold (Fin d → ℂ) D)
      (TopCat.ofHom ⟨u,hu.continuous⟩) y, C.NormalBound (Montel.smooth T) (manifoldMap hu) M)
    (q : ℕ) : Coherent _ (manifoldImage hu q M) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin n → ℂ) T
  apply of_normal (manifoldMap hu) (manifold_atlas T) (Montel.smooth T) hM _ q
  intro p
  obtain ⟨C⟩ := pairCover (f := TopCat.ofHom ⟨u,hu.continuous⟩) (manifold_atlas (d := d) D) hf p
  exact ⟨C,h p C⟩

end

section
variable [ChartedSpace (Fin 1 → ℂ) Y] [IsManifold 𝓘(ℂ,Fin 1 → ℂ) ∞ Y]
variable [T2Space Y] {T : Opens Y}

omit [T2Space Y] in
theorem curve_coordinate (p : T) :
    ∃ (U : Opens T) (hp : p ∈ U) (s : (onOpen (manifold (Fin 1 → ℂ) T) U).Global),
      SteinOpen (manifold (Fin 1 → ℂ) T) U ∧
      (∀ y : U, (onOpen (manifold (Fin 1 → ℂ) T) U).val s y =
        (chartAt (Fin 1 → ℂ) p.val y.val.val 0 - chartAt (Fin 1 → ℂ) p.val p.val 0)) ∧
      {y | (onOpen (manifold (Fin 1 → ℂ) T) U).val s y = 0} = {⟨p,hp⟩} := by
  let e := chartAt (Fin 1 → ℂ) p.val
  let V : Opens T := ⟨Subtype.val ⁻¹' e.source,e.open_source.preimage continuous_subtypeVal⟩
  have hx : p.val ∈ e.source := mem_chart_source _ _
  obtain ⟨U,i,hp,hs⟩ := manifold_atlas (d := 1) T p V hx
  let t (z : Fin 1 → ℂ) := z 0 - e p.val 0
  let W := Open.up U ⊤
  have hm : ContMDiffOn 𝓘(ℂ,Fin 1 → ℂ) 𝓘(ℂ,Fin 1 → ℂ) ∞ e e.source := contMDiffOn_chart
  have h : ContMDiffOn 𝓘(ℂ,Fin 1 → ℂ) 𝓘(ℂ) ∞ (t ∘ e) (ambientOpen T W) := by
    rintro _ ⟨_,⟨x,_,rfl⟩,rfl⟩
    have ht : AnalyticAt ℂ t (e x.val.val) :=
      ((ContinuousLinearMap.proj 0 : (Fin 1 → ℂ) →L[ℂ] ℂ).analyticAt _).sub analyticAt_const
    exact (((contMDiffAt_iff_contDiffAt (n := ∞)).mpr ht.contDiffAt).comp x.val.val (f := e)
      (hm.contMDiffAt (e.open_source.mem_nhds (i x.property)))).contMDiffWithinAt
  refine ⟨U,hp,sectionOfFunction T W (t ∘ e) h,hs,fun _ => rfl,?_⟩
  ext x
  change e x.val.val 0 - e p.val 0 = 0 ↔ x = ⟨p,hp⟩
  rw [sub_eq_zero]
  exact ⟨fun he => Subtype.ext (Subtype.ext (e.injOn (i x.property) hx
    (funext fun j => by rw [Subsingleton.elim j 0]; exact he))),by rintro rfl; rfl⟩

theorem curve_parameter {u : D → T}
    (hu : ContMDiff 𝓘(ℂ,Fin d → ℂ) 𝓘(ℂ,Fin 1 → ℂ) ∞ u) (hf : IsProperMap u) (p : T) :
    ∃ (U : Opens T) (hp : p ∈ U) (s : (onOpen (manifold (Fin 1 → ℂ) T) U).Global),
      {y | (onOpen (manifold (Fin 1 → ℂ) T) U).val s y = 0} = {⟨p,hp⟩} ∧
      (∀ y : U, (onOpen (manifold (Fin 1 → ℂ) T) U).val s y =
        (chartAt (Fin 1 → ℂ) p.val y.val.val 0 - chartAt (Fin 1 → ℂ) p.val p.val 0)) ∧
      ∀ {L : SheafOfModules.{0} (structureSheaf (E := Fin d → ℂ) D)}, Coherent _ L →
        ∀ q k : ℕ, Coherent _ (Cuts.quotient (Open.restrict U (manifoldImage hu q L)) (s^k)) ∧
          Coherent _ (Cuts.torsion (Open.restrict U (manifoldImage hu q L)) (s^k)) := by
  let _ := ChartedSpace.locallyCompactSpace (Fin d → ℂ) D
  let _ := ChartedSpace.locallyCompactSpace (Fin 1 → ℂ) T
  obtain ⟨U,hp,s,hs,he,hz⟩ := curve_coordinate p
  refine ⟨U,hp,s,hz,he,?_⟩
  intro L hL q k
  exact near_parameter (manifoldMap hu) (Montel.smooth D) (manifold_atlas (d := d) D)
    (manifold_atlas T) hf hL hs s (by rw [hz]; exact finite_singleton _) q k

end

end Oka.Grauert
