module

public import Oka.EmbeddedStein
public import Oka.SteinTransport

/-! Stein domains in finite-dimensional complex normed spaces.
The hull is defined directly using holomorphic functions in the ambient manifold. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000
open AnalyticSheaf Transfer Cartan
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]


section
variable (V) {X : Type} [TopologicalSpace X] [ChartedSpace V X]

def manifold (D : Opens X) : Functions D where
  R := structureSheaf (E := V) D
  ev := fun p => sectionValue p
  res := fun _ _ _ => rfl
  ext := fun h => section_ext_value _ _ h
  cont := by
    intro U s
    have h := (functionOfSection_holomorphic D U s).continuousOn
    have he : (fun p : U => sectionValue p s) =
        (fun p : U => functionOfSection D U s p.val) :=
      funext (fun p => (functionOfSection_value D U s p).symm)
    have ht : Continuous (fun p : U => functionOfSection D U s p.val) :=
      h.comp_continuous (continuous_subtypeVal.comp continuous_subtypeVal)
        (fun p => ⟨p.val,p.property,rfl⟩)
    exact (show Continuous (fun p : U => sectionValue p s) by rw [he]; exact ht)

def HolomorphicHull (D : Opens X) (K : Set D) : Set D :=
  {p | ∀ f : X → ℂ, ContMDiffOn 𝓘(ℂ, V) 𝓘(ℂ) ∞ f D →
    ∀ r : ℝ, (∀ q ∈ K, ‖f q‖ ≤ r) → ‖f p‖ ≤ r}

def HolomorphicallyConvex (D : Opens X) : Prop :=
  ∀ K : Set D, IsCompact K → IsCompact (HolomorphicHull V D K)

theorem hull_eq (D : Opens X) (K : Set D) : (manifold V D).hull K = HolomorphicHull V D K := by
  ext p
  constructor
  · intro h f hf r hb
    exact h (sectionOfFunction D ⊤ f (by rw [ambientOpen_top]; exact hf)) r hb
  · intro h s r hb
    let f := functionOfSection D ⊤ (E := V) s
    have he (q : D) : f q.val = (manifold V D).val s q :=
      functionOfSection_value D ⊤ s ⟨q,trivial⟩
    rw [← he]
    exact h f (by simpa only [ambientOpen_top] using functionOfSection_holomorphic D ⊤ (E := V) s)
      r (fun q hq => by rw [he]; exact hb q hq)

end

variable [FiniteDimensional ℂ V] {D : Opens V}

theorem domain_presentation (D : Opens V) :
    Presentation (manifold V D) (Subtype.val : D → V) where
  embedding := Topology.IsEmbedding.subtypeVal
  analytic p := by
    refine ⟨0,fun _ _ => 0,fun _ => analyticAt_const,?_⟩
    filter_upwards [D.isOpen.mem_nhds p.property] with z hz
    exact ⟨fun _ => fun _ => rfl,fun _ => ⟨⟨z,hz⟩,rfl⟩⟩
  pull U g hg := ⟨sectionOfAnalytic D U g (by
    rintro _ ⟨x,hx,rfl⟩; exact hg x hx),fun _ => rfl⟩
  localRep p U hp a := by
    refine ⟨functionOfSection D U (E := V) a,
      functionOfSection_analytic D U a _ ⟨p,hp,rfl⟩,Eventually.of_forall fun x hx => ?_⟩
    exact (functionOfSection_value D U a ⟨x,hx⟩).symm

theorem domain_stein (hc : HolomorphicallyConvex V D) : IsStein (manifold V D) :=
  (domain_presentation D).stein (fun K hk => by rw [hull_eq]; exact hc K hk)

variable {M : SheafOfModules.{0} (structureSheaf (E := V) D)}

theorem domain_theoremB (hc : HolomorphicallyConvex V D)
    (h : Coherent (structureSheaf (E := V) D) M) {q : ℕ} (hq : 0 < q) :
    Subsingleton (((SheafOfModules.toSheaf _).obj M).H q) := by
  let := FiniteDimensional.proper ℂ V
  let := D.isOpen.isLocallyClosed.locallyCompactSpace
  exact (domain_stein hc).transportB (R := structureSheaf (E := V) D) (N := M) rfl h hq

theorem domain_theoremA (hc : HolomorphicallyConvex V D)
    (h : Coherent (structureSheaf (E := V) D) M) :
    Epi (M.freeHomEquiv.symm (id : M.sections → M.sections)) := by
  let := FiniteDimensional.proper ℂ V
  let := D.isOpen.isLocallyClosed.locallyCompactSpace
  exact (domain_stein hc).transportA (R := structureSheaf (E := V) D) (N := M) rfl h

end Oka.Stein
