module

public import Oka.Induction
public import Oka.FibreDivision

/-! Uniform finite generation of vanishing functions and finite systems of linear tests.
All coefficients in local combinations are holomorphic on a neighbourhood of the test point. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Second
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]


def Vanish (Z : Set V) (p : V) : Prop :=
  ∃ (n : ℕ) (g : Fin n → V → ℂ), (∀ i, AnalyticAt ℂ (g i) p) ∧
    (∀ᶠ x in 𝓝 p, x ∈ Z → ∀ i, g i x = 0) ∧
    ∀ᶠ q in 𝓝 p, ∀ f : V → ℂ, AnalyticAt ℂ f q →
      (∀ᶠ z in 𝓝 q, z ∈ Z → f z = 0) →
      ∃ c : Fin n → V → ℂ, (∀ i, AnalyticAt ℂ (c i) q) ∧
        ∀ᶠ z in 𝓝 q, f z = ∑ i, c i z * g i z

theorem Vanish.congr {Z T : Set V} {p : V} (h : Vanish Z p)
    (e : ∀ᶠ z in 𝓝 p, z ∈ Z ↔ z ∈ T) : Vanish T p := by
  obtain ⟨n, g, ha, hz, hg⟩ := h
  refine ⟨n, g, ha, ?_, ?_⟩
  · filter_upwards [e, hz] with z he hzg ht using hzg (he.mpr ht)
  · filter_upwards [e.eventually_nhds, hg] with q he hq f hf hv
    apply hq f hf
    filter_upwards [he, hv] with z he' h' hz' using h' (he'.mp hz')

theorem Vanish.full (p : V) : Vanish univ p := by
  refine ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, Eventually.of_forall
    (fun _ _ i => Fin.elim0 i), Eventually.of_forall ?_⟩
  intro q f _ hv
  refine ⟨fun _ _ => 0, fun _ => analyticAt_const, ?_⟩
  filter_upwards [hv] with z hz
  simpa using hz (mem_univ z)

theorem Vanish.empty (p : V) : Vanish ∅ p := by
  refine ⟨1, fun _ _ => 1, fun _ => analyticAt_const, by simp, Eventually.of_forall ?_⟩
  intro q f hf _
  exact ⟨fun _ => f, fun _ => hf, by simp⟩

def AnalyticSetAt (Z : Set V) (p : V) : Prop :=
  ∃ (n : ℕ) (f : Fin n → V → ℂ), (∀ i, AnalyticAt ℂ (f i) p) ∧
    ∀ᶠ x in 𝓝 p, x ∈ Z ↔ ∀ i, f i x = 0

def OkaII (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] : Prop :=
  ∀ (Z : Set V) (p : V), AnalyticSetAt Z p → Vanish Z p

theorem AnalyticSetAt.full (p : V) : AnalyticSetAt univ p :=
  ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩

theorem AnalyticSetAt.cut {Z : Set V} {p : V} (h : AnalyticSetAt Z p)
    {f : V → ℂ} (hf : AnalyticAt ℂ f p) : AnalyticSetAt {x | x ∈ Z ∧ f x = 0} p := by
  obtain ⟨n, g, ha, he⟩ := h
  refine ⟨n+1, Fin.cons f g, ?_, ?_⟩
  · rw [Fin.forall_fin_succ]
    simpa using And.intro hf ha
  · filter_upwards [he] with x hx
    simp [Fin.forall_fin_succ, hx, and_comm]

theorem AnalyticSetAt.cuts {Z : Set V} {p : V} (h : AnalyticSetAt Z p)
    {α : Type} [Fintype α] (f : α → V → ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) p) :
    AnalyticSetAt {x | x ∈ Z ∧ ∀ i, f i x = 0} p := by
  suffices ∀ s : Finset α, AnalyticSetAt {x | x ∈ Z ∧ ∀ i ∈ s, f i x = 0} p by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert a s _ ih =>
    convert ih.cut (hf a) using 1
    ext x
    simp [and_assoc, and_left_comm, and_comm]

variable {ι : Type}

def combine {m : ℕ} (G : Fin m → ι → V → ℂ) (x : V) (v : Fin m → ℂ) (i : ι) : ℂ :=
  ∑ j, v j * G j i x

def Generated (p : V) (B : V → (ι → ℂ) → Prop) : Prop :=
  ∃ (m : ℕ) (G : Fin m → ι → V → ℂ), (∀ j i, AnalyticAt ℂ (G j i) p) ∧
    (∀ᶠ x in 𝓝 p, ∀ v, B x (combine G x v)) ∧
    ∀ᶠ q in 𝓝 p, ∀ f : ι → V → ℂ, (∀ i, AnalyticAt ℂ (f i) q) →
      (∀ᶠ x in 𝓝 q, B x (fun i => f i x)) →
      ∃ c : Fin m → V → ℂ, (∀ j, AnalyticAt ℂ (c j) q) ∧
        ∀ᶠ x in 𝓝 q, ∀ i, f i x = combine G x (fun j => c j x) i

def Restricts (p : V) (C : V → (ι → ℂ) → Prop) : Prop :=
  ∀ B, Generated p B → Generated p (fun x v => B x v ∧ C x v)

variable {p : V} {B C D : V → (ι → ℂ) → Prop}

theorem Generated.congr (h : Generated p B) (e : ∀ x v, B x v ↔ C x v) :
    Generated p C := by
  rwa [show C = B by funext x v; exact propext (e x v).symm]

theorem Restricts.congr (h : Restricts p B) (e : ∀ x v, B x v ↔ C x v) :
    Restricts p C := by
  rwa [show C = B by funext x v; exact propext (e x v).symm]

theorem Restricts.trivial (p : V) : Restricts p (fun _ (_ : ι → ℂ) => True) := by
  intro B hB
  simpa

theorem Restricts.and (h : Restricts p B) (k : Restricts p C) :
    Restricts p (fun x v => B x v ∧ C x v) := by
  intro D hD
  exact (k _ (h _ hD)).congr (fun _ _ => and_assoc)

theorem Restricts.all {α : Type} [Fintype α] (F : α → V → (ι → ℂ) → Prop)
    (h : ∀ i, Restricts p (F i)) : Restricts p (fun x v => ∀ i, F i x v) := by
  suffices ∀ s : Finset α, Restricts p (fun x v => ∀ i ∈ s, F i x v) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Restricts.trivial (ι := ι) p)
  | @insert a s _ ih => exact ((h a).and ih).congr (fun _ _ => by simp)

theorem Restricts.generated [Fintype ι] (h : Restricts p C) : Generated p C := by
  have ht : Generated p (fun _ (_ : ι → ℂ) => True) := by
    let e := Fintype.equivFin ι
    refine ⟨_, fun j i _ => if e i = j then 1 else 0, fun _ _ => analyticAt_const,
      by simp, Eventually.of_forall ?_⟩
    intro q f hf _
    refine ⟨fun j => f (e.symm j), fun _ => hf _, Eventually.of_forall ?_⟩
    intro x i
    simp [combine]
  simpa using h _ ht

end Oka.Second
