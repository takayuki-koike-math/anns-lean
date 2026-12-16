module

public import Oka.CutPlace

/-! Bounds for local embedding dimension can be chosen independently on the members of the cover. No single dimension bound is needed for the source. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Montel
variable {X : Type} [TopologicalSpace X] {A : Functions X} {M : SheafOfModules.{0} A.R}
variable {U W L : Opens X} {I : Type} [Fintype I]
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {d : ℕ}


def Bound (A : Functions X) (U : Opens X) :=
  ∀ W : Opens X, W ≤ U → ∃ n : ℕ, EmbeddingDimensionLE (onOpen A W) n

omit [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X] in
theorem dimension_of_coordinates (s : I → A.Global) (h : ∀ p, A.Represents s p) :
    EmbeddingDimensionLE A (Module.finrank ℂ (I → ℂ)) := by
  let b := Fintype.equivFin I
  have hdim : Module.finrank ℂ (I → ℂ) = Fintype.card I := by simp
  rw [hdim]
  let S := fun i => s (b.symm i)
  let t (v : Fin (Fintype.card I) → ℂ) (i : I) := v (b i)
  have ht (x : X) : t (A.tuple S x) = A.tuple s x := by
    funext i
    simp [Functions.tuple,S,t]
  intro p
  refine ⟨⊤,trivial,S,?_⟩
  intro V hp a
  obtain ⟨g,hg,he⟩ := h p V hp a
  refine ⟨g ∘ t,?_,?_⟩
  · change AnalyticAt ℂ (g ∘ t) (A.tuple S p)
    apply hg.comp_of_eq _ (ht p)
    exact (show (Fin (Fintype.card I) → ℂ) →L[ℂ] (I → ℂ) from
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (b i)).analyticAt _
  filter_upwards [he] with y hy _ hV
  change _ = g (t (A.tuple S y))
  rw [ht,hy hV]

omit [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X] in
theorem bounded_stein (a : Atlas A) (p : X) (hp : p ∈ U) :
    ∃ W : Opens X, W ≤ U ∧ p ∈ W ∧ SteinOpen A W ∧ Bound A W := by
  obtain ⟨O,i,ho,H⟩ := a p U hp
  obtain ⟨J,fj,s,T,ht,hc⟩ := IsStein.coordinates H ⟨p,ho⟩
  obtain ⟨W,k,hw,hs⟩ := a p (Open.up O T) ((Open.up_mem _ _).mpr ht)
  have le : W ≤ O := k.trans (Open.up_le _)
  refine ⟨W,le.trans i,hw,hs,?_⟩
  intro L m
  let c := chart_of_le A (m.trans le)
  obtain ⟨t,he⟩ := c.tuple s
  have h := c.coords he hc
  exact ⟨_,dimension_of_coordinates t fun x => h.repr x
    ((Open.up_mem O (Set.inclusion (m.trans le) x)).mp (k (m x.property)))⟩

theorem place_near (a : Atlas A) (p : X) (hp : p ∈ U) :
    ∃ W : Opens X, W ≤ U ∧ p ∈ W ∧ Nonempty (Place A W) := by
  obtain ⟨W,i,hp,H,h⟩ := bounded_stein a p hp
  obtain ⟨d,hd⟩ := h W le_rfl
  exact ⟨W,i,hp,place H hd⟩

end Oka.Grauert.Cut
