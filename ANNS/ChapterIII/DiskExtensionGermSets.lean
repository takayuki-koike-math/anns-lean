module

public import ANNS.ChapterIII.DiskExtensionThin

/-! # ANNS III.2.88. Finite incidence conditions on ordered tuples. -/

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
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Plurisubharmonic Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second
variable {n m k q : ℕ} {U V Z W K : Set (H n)} {x p : H n} {u v h : H n → ℝ}
    {c b t : ℝ}
open MeasureTheory Poles
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : Set E} {a : E}

theorem germ_congr (ha : AnalyticSetAt A a) (he : ∀ᶠ y in 𝓝 a, y ∈ A ↔ y ∈ B) :
    AnalyticSetAt B a := by
  obtain ⟨k,f,hf,h⟩ := ha
  exact ⟨k,f,hf,(he.and h).mono fun _ hy => hy.1.symm.trans hy.2⟩

theorem germ_inter (ha : AnalyticSetAt A a) (hb : AnalyticSetAt B a) :
    AnalyticSetAt (A ∩ B) a := by
  obtain ⟨k,f,hf,h⟩ := hb
  apply germ_congr (ha.cuts f hf)
  filter_upwards [h] with y hy
  exact and_congr_right' hy.symm

theorem germ_union (ha : AnalyticSetAt A a) (hb : AnalyticSetAt B a) :
    AnalyticSetAt (A ∪ B) a := by
  obtain ⟨k,f,hf,hf'⟩ := ha
  obtain ⟨l,g,hg,hg'⟩ := hb
  apply germ_congr ((AnalyticSetAt.full a).cuts
    (fun ij : Fin k × Fin l => f ij.1 * g ij.2) fun ij => (hf ij.1).mul (hg ij.2))
  filter_upwards [hf',hg'] with y hy hy'
  simp only [mem_univ,true_and,mem_union,hy,hy',Pi.mul_apply]
  constructor
  · intro h
    by_cases h0 : ∀ i, f i y = 0
    · exact Or.inl h0
    push Not at h0
    obtain ⟨i,hi⟩ := h0
    exact Or.inr fun j => (mul_eq_zero.mp (h (i,j))).resolve_left hi
  rintro (h|h) ij
  · exact mul_eq_zero_of_left (h _) _
  exact mul_eq_zero_of_right _ (h _)

theorem germ_empty (a : E) : AnalyticSetAt ∅ a :=
  germ_congr (GradientGraph.analytic_zeros (f := fun _ : E => (1:ℂ))
    (p := a) analyticAt_const) (Eventually.of_forall fun _ => by simp)

theorem germ_all {ι : Type} [Fintype ι] {P : ι → E → Prop}
    (h : ∀ i, AnalyticSetAt {y | P i y} a) : AnalyticSetAt {y | ∀ i, P i y} a := by
  suffices hs : ∀ s : Finset ι, AnalyticSetAt {y | ∀ i ∈ s, P i y} a by
    simpa using hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using AnalyticSetAt.full a
  | @insert i s _ ih =>
    exact germ_congr (germ_inter (h i) ih) (Eventually.of_forall fun y => by simp)

theorem germ_some {ι : Type} [Fintype ι] {P : ι → E → Prop}
    (h : ∀ i, AnalyticSetAt {y | P i y} a) : AnalyticSetAt {y | ∃ i, P i y} a := by
  suffices hs : ∀ s : Finset ι, AnalyticSetAt {y | ∃ i ∈ s, P i y} a by
    simpa using hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using germ_empty a
  | @insert i s _ ih =>
    exact germ_congr (germ_union (h i) ih) (Eventually.of_forall fun y => by simp)

theorem germ_eq {f g : E → H n} (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    AnalyticSetAt {y | f y = g y} a :=
  germ_congr (GradientGraph.analytic_zeros (hf.sub hg))
    (Eventually.of_forall fun _ => by simp [sub_eq_zero])

theorem germ_collision {s : E → Fin q → H n} (hs : ∀ i, AnalyticAt ℂ (fun y => s y i) a) :
    AnalyticSetAt {y | ¬ Injective (s y)} a := by
  apply germ_congr (germ_some (ι := {ij : Fin q × Fin q // ij.1 ≠ ij.2})
    (P := fun ij y => s y ij.val.1 = s y ij.val.2)
    fun ij => germ_eq (hs ij.val.1) (hs ij.val.2))
  apply Eventually.of_forall
  intro y
  constructor
  · rintro ⟨ij,hij⟩ h
    exact ij.property (h hij)
  intro h
  by_contra hn
  apply h
  exact fun i j hij => by_contra fun he => hn ⟨⟨(i,j),he⟩,hij⟩

end ANNS.ChapterIII.DiskExtension

