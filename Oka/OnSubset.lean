module

public import Oka.WeakSheaf

/-! Regular and weak functions as sheaves on the analytic subspace itself. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Intrinsic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X]
open AnalyticSheaf SiteSections Third
variable (E) (Z S : Set X)

/-- Use functions on all of Z, locally extendible at each point. The bound
in WeakNear is automatic at such points by local extendibility. -/
abbrev structureOn (Z : Set X) := Third.ringSheaf E Z Z

variable {E Z S} {a : X} {f : X → ℂ}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X] in
theorem regular_iff (ha : a ∈ Z) :
    WeakNear E Z a f ↔ ∃ g, HolNear E g a ∧ ∀ᶠ z in 𝓝 a, z ∈ Z → g z = f z := by
  constructor
  · rintro ⟨_,_,h⟩
    exact (h.self_of_nhds ha).1
  · rintro ⟨g,hg,he⟩
    exact (weak_of_hol Z hg).congr he

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X] in
theorem restrict_regular (h : S ⊆ Z) (ha : a ∈ Z) (hf : WeakNear E Z a f) :
    WeakNear E S a f := by
  obtain ⟨g,hg,he⟩ := (regular_iff ha).mp hf
  exact (weak_of_hol S hg).congr (he.mono fun _ hz hs => hz (h hs))

omit [ChartedSpace E X] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X] in
theorem relative_near {U : Opens Z} {q : Z} (hq : q ∈ U) :
    ∀ᶠ z in 𝓝 q.val, ∀ hz : z ∈ Z, (⟨z,hz⟩ : Z) ∈ U := by
  obtain ⟨L,ho,he⟩ := isOpen_induced_iff.mp U.isOpen
  have hm : q.val ∈ L := show q ∈ (Subtype.val : Z → X) ⁻¹' L by rw [he]; exact hq
  filter_upwards [ho.mem_nhds hm] with z hz hz'
  change (⟨z,hz'⟩ : Z) ∈ (U : Set Z)
  rw [← he]
  exact hz

variable (E Z S)

def makeSection (U : Opens Z) (g : X → ℂ) (h : ∀ x : U, WeakNear E S x.val.val g) :
    WeakSection E Z S U :=
  ⟨fun x _ => g x.val, TopCat.PrelocalPredicate.sheafifyOf
    (P := weakPredicate E Z S) ⟨g,h,fun _ _ => rfl⟩⟩

def scalar (U : Opens Z) (g : X → ℂ) (h : ∀ x : U, HolNear E g x.val.val) :
    WeakSection E Z Z U := makeSection E Z Z U g (fun x => weak_of_hol _ (h x))

theorem represent (h : S ⊆ Z) (U : Opens Z) (s : WeakSection E Z S U) :
    ∃ f : X → ℂ, (∀ (x : U) (z : PLift (x.val.val ∈ S)), s.val x z = f x.val) ∧
      ∀ x : U, WeakNear E S x.val.val f := by
  let R := fun (u : X) (c : ℂ) => ∀ (x : U), x.val.val = u → ∀ hx : PLift (x.val.val ∈ S),
    s.val x hx = c
  have ex (u : X) : ∃ c, R u c := by
    by_cases hz : ∃ x : U, x.val.val = u ∧ x.val.val ∈ S
    · obtain ⟨x,rfl,hx⟩ := hz
      refine ⟨s.val x ⟨hx⟩, ?_⟩
      intro y hy _
      have he : y = x := Subtype.ext (Subtype.ext hy)
      subst y
      rfl
    · exact ⟨0,fun x h hx => (hz ⟨x,h,hx.down⟩).elim⟩
  choose f hf using ex
  refine ⟨f, fun x z => hf _ x rfl z, ?_⟩
  intro x
  obtain ⟨W,hW,i,g,hg,he⟩ := s.property x
  apply (hg ⟨x.val,hW⟩).congr
  filter_upwards [relative_near hW] with z hz hs
  let y : W := ⟨⟨z,h hs⟩,hz (h hs)⟩
  exact (he y ⟨hs⟩).trans (hf _ ⟨y.val,i.le y.property⟩ rfl ⟨hs⟩)

def scalarValue {U : Opens Z} (x : U) : WeakSection E Z Z U →+* ℂ :=
  ringValue E Z Z U x x.val.property

theorem scalar_ext {U : Opens Z} (s t : WeakSection E Z Z U)
    (he : ∀ x : U, scalarValue E Z x s = scalarValue E Z x t) : s = t :=
  Subtype.ext (funext fun x => funext fun _ => he x)

theorem scalar_lift {U : Opens Z} (s : WeakSection E Z Z U) (q : Z) (hq : q ∈ U) :
    ∃ g, HolNear E g q.val ∧ ∀ᶠ z in 𝓝 q.val, ∀ x : U, x.val.val = z → g z = scalarValue E Z x s := by
  obtain ⟨f,he,hf⟩ := represent E Z Z subset_rfl U s
  obtain ⟨g,hg,hge⟩ := (regular_iff q.property).mp (hf ⟨q,hq⟩)
  refine ⟨g,hg,?_⟩
  filter_upwards [hge] with z hz
  rintro x rfl
  exact (hz x.val.property).trans (he x ⟨x.val.property⟩).symm

end Oka.Intrinsic
