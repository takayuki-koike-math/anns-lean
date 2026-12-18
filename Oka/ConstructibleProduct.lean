module

public import Oka.ConstructibleAgreement

/-! Constructibility of a dependent tuple with locally finite variation, with no finiteness assumption on its index type. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Constructible
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 285000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {α β : Type} {H : X → α} {G : X → β}
variable {ι : Type} {V : ι → Type} {R : ι → Set X} {J : ∀ i, X → V i}

theorem Stratified.product (s : ∀ i, Stratified X (J i))
    (w : ∀ K : Set X, IsCompact K → ∃ A : Set ι, A.Finite ∧
      ∀ i ∉ A, ∀ x ∈ K, ∀ y ∈ K, J i x = J i y) :
    Stratified X (fun x i => J i x) := by
  constructor
  · intro K h
    obtain ⟨A,a,b⟩ := w K h
    let _ := a.to_subtype
    let r : (∀ i, V i) → ∀ i : A, V i := fun t i => t i
    have k := Set.Finite.pi' (t := fun i : A => J i '' K)
      (fun i => (s i).finite h)
    apply Set.Finite.of_finite_image (f := r)
    · apply k.subset
      rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ i
      exact ⟨x,hx,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ e
      funext i
      by_cases t : i ∈ A
      · exact congrFun e ⟨i,t⟩
      · exact b i t x hx y hy
  · intro u K h
    obtain ⟨A,a,b⟩ := w K h
    by_cases e : ∃ x ∈ K, (fun i => J i x) = u
    · obtain ⟨x,hx,rfl⟩ := e
      apply (On.finite_inter a (fun i => {y | J i y = J i x})
        (fun i _ => (s i).level _ h)).congr
      intro y hy
      exact ⟨fun m => funext (fun i => if t : i ∈ A then m i t else b i t y hy x hx),
        fun m i _ => congrFun m i⟩
    · exact (On.empty X K).congr (fun x hx => iff_of_false (notMem_empty _) (fun t => e ⟨x,hx,t⟩))

theorem Stratified.locally_finite (s : ∀ i, Stratified X (J i)) (l : LocallyFinite R)
    (e : ∀ i x y, x ∉ R i → y ∉ R i → J i x = J i y) :
    Stratified X (fun x i => J i x) := by
  refine Stratified.product s fun K k =>
    ⟨_,l.finite_nonempty_inter_compact k,fun i b x hx y hy =>
      e i x y (fun m => b ⟨x,m,hx⟩) (fun m => b ⟨y,m,hy⟩)⟩

theorem Stratified.tuple [Finite ι] (s : ∀ i, Stratified X (J i)) :
    Stratified X (fun x i => J i x) :=
  Stratified.product s fun _ _ => ⟨univ,finite_univ,fun i h => (h (mem_univ i)).elim⟩
end Oka.Grauert.AnalyticSpace.Constructible
