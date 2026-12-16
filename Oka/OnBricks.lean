module

public import Oka.Systems
public import Oka.PatchRank

/-! Finite shrinking and linear algebra of local expressions on a compact set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan.Sec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open AnalyticSheaf Transfer
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Opens V} {R : Axes V} {K A B : Set V} {U W T Y : Opens D}
variable {I J L : Type}
variable {M : Mod D}


def common (U : Opens D) (f : I → Opens D) [Fintype I] : Opens D :=
  U ⊓ ⟨⋂ i, (f i : Set D),isOpen_iInter_of_finite (fun i => (f i).isOpen)⟩

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] in
theorem many [Fintype I] (hu : K ⊆ region U) {C : Opens D → Type}
    (P : ∀ _i : I, ∀ {T : Opens D}, T ≤ U → C T → Prop)
    (hr : ∀ {T W : Opens D} (j : W ≤ T) (k : T ≤ U) i c, P i k c → ∃ d, P i (j.trans k) d)
    (h : ∀ i, ∃ T : Opens D, K ⊆ region T ∧ ∃ k : T ≤ U, ∃ c, P i k c) :
    ∃ T : Opens D, K ⊆ region T ∧ ∃ k : T ≤ U, ∃ c : I → C T, ∀ i, P i k (c i) := by
  choose W hw k c hc using h
  have ha : K ⊆ region (common U W) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := hu hx
    exact mem_region.mpr ⟨hp,mem_iInter.mpr fun i => mem_region.mp (hw i hx)⟩
  have hj (i) : common U W ≤ W i := fun _ hx => mem_iInter.mp hx.2 i
  choose b hb using fun i => hr (hj i) (k i) _ _ (hc i)
  exact ⟨_,ha,inf_le_left,b,hb⟩

def Represented [Fintype J] (g : J → Vec M I U) (s : Vec M I U) (K : Set V) :=
  ∃ W : Opens D, K ⊆ region W ∧ ∃ i : W ≤ U,
    ∃ b : Row J W, combine (cutRows i g) b = rest M i s

def Lifts (D : Opens V) (K : Set V) : Prop :=
  ∀ {M : Mod D}, Coherent (OX D) M →
    ∀ {I J : Type} [Fintype I] [Fintype J] {U : Opens D}, K ⊆ region U →
    ∀ (g : J → Vec M I U) (s : Vec M I U),
      (∀ x ∈ K, Represented g s {x}) → Represented g s K

def HasGenerators (D : Opens V) (K : Set V) : Prop :=
  ∀ {M : Mod D}, Coherent (OX D) M →
    ∀ {I : Type} [Fintype I] {U : Opens D}, K ⊆ region U →
    ∀ (P : Sys M I U), P.Finite → Generated P K

omit [FiniteDimensional ℂ V]
variable [Fintype J]

theorem combine_def (g : J → Vec M I U) (a : Row J U) :
    combine g a = ∑ j, a j • g j := rfl

theorem combine_single (g : J → Vec M I U) (j : J) :
    combine g (Pi.single j 1) = g j := by
  rw [combine_def,Finset.sum_eq_single j]
  · rw [Pi.single_eq_same,one_smul]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk,zero_smul]
  · simp

theorem combine_comp [Fintype L] (g : J → Vec M I U) (b : L → Row J U) (c : Row L U) :
    combine g (∑ l, c l • b l) = combine (fun l => combine g (b l)) c := by
  rw [combine_def (J := L),map_sum]
  simp only [map_smul]

theorem Spans.restrict {P : Sys M I Y} {i : U ≤ Y} {g : J → Vec M I U}
    (h : Spans P i g) (j : W ≤ U) : Spans P (j.trans i) (cutRows j g) := by
  refine ⟨fun l => P.restrict (h.1 l) j,?_⟩
  intro T k t ht x hx
  obtain ⟨Q,a,ha,b,hb⟩ := h.2 (k.trans j) t ht x hx
  exact ⟨Q,a,ha,b,by rwa [cut_cut]⟩

theorem Lifts.represent [Fintype I] {P : Sys M I Y} {i : U ≤ Y} {g : J → Vec M I U}
    (h : Lifts D K) (hM : Coherent (OX D) M) (hu : K ⊆ region U)
    (hg : Spans P i g) {s : Vec M I U} (hs : P.ok i s) : Represented g s K := by
  apply h hM hu
  intro x hx
  obtain ⟨p,hp,rfl⟩ := hu hx
  obtain ⟨T,k,ht,b,hb⟩ := hg.2 le_rfl s hs p hp
  exact ⟨T,singleton_subset_iff.mpr (mem_region.mpr ht),k,b,hb⟩

theorem Lifts.represent_many [Fintype I] [Fintype L]
    {P : Sys M I Y} {i : U ≤ Y} {g : J → Vec M I U}
    (h : Lifts D K) (hM : Coherent (OX D) M) (hu : K ⊆ region U)
    (hg : Spans P i g) {s : L → Vec M I U} (hs : ∀ l, P.ok i (s l)) :
    ∃ W : Opens D, K ⊆ region W ∧ ∃ j : W ≤ U, ∃ b : L → Row J W,
      ∀ l, combine (cutRows j g) (b l) = rest M j (s l) := by
  apply many hu (C := Row J) (fun l {_} j b => combine (cutRows j g) b = rest M j (s l)) _
    (fun l => h.represent hM hu hg (hs l))
  intro T W j k l c he
  have hh := congrArg (rest M j) he
  exact ⟨pull j c,by rwa [rest_combine,cut_cut,rest_rest] at hh⟩

end Oka.Cartan.Sec
