module

public import Oka.BlockClasses

/-! Finiteness of the higher direct images over a point for every coherent
module, with no topology on the space of sections of that module. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Blocks
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Cech Montel
open Compact (Inside scalar ev_scalar)
open scoped Pointwise
variable {X I : Type} [TopologicalSpace X] {A : Functions X} {l : List I}
variable {M : SheafOfModules.{0} A.R}
variable {Ω Λ Γ Δ : I → Opens X} {n q : ℕ}
variable (sm : Smooth A)
variable {P Q : Layout l}
variable {Ξ Ψ : I → Opens X}
open Form
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable (g : Map A B f) (J : InjectiveResolution M)
open Resolution
variable {L : Basis Ξ M l (q+1)} {k : Δ ≤ Ξ}
variable [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
variable {Z : Set X}


include sm in
theorem finite_sections (b : B.Calculus)
    (hM : Coherent A.R M) (C : Six A Z) (hc : Supports M (C.l.toFinset.sup C.Δ)) (q : ℕ) :
    ∃ s : Set (Sec (H g.ringMap J q) ⊤), s.Finite ∧
      ∀ t : Sec (push g.ringMap (syz J q)) ⊤, action (π g.ringMap J q) ⊤ t ∈ Submodule.span (constants B ⊤) s := by
  obtain ⟨R⟩ := Basis.exists_basis hM C.sP C.f C.l (q+1)
  obtain ⟨T⟩ := Basis.exists_basis hM C.sP C.f C.l q
  obtain ⟨m⟩ := model hM C.sX C.e J R T
  have hl : Leray M C.Λ ⊤ C.l := leray hM C.sL
  have hg : Leray M C.Γ ⊤ C.l := leray hM C.sG
  let i := C.a.le.trans (C.b.le.trans C.d.le)
  let r := C.a.le.trans C.b.le
  let k := i.trans C.e.le
  obtain ⟨s,hs,he,h⟩ := System.finite sm m.B m.D C.a C.b C.d
    (m.extend (C.b.le.trans C.d.le) C.sL C.sG (C.mid hc) hl hg)
  have rep (u : s) : ∃ (x : Vec A R.slots C.Δ) (z : Sec (push g.ringMap (syz J q)) ⊤),
      read x = u.val ∧ Linked g J (R.out k x) z := by
    obtain ⟨y,⟨_,hy⟩,ey⟩ := he u.property
    have hx := (m.cycles i C.sD _).mp ⟨trim r y,m.B.cut r hy,m.B.natural r y⟩
    obtain ⟨z,hz⟩ := Link.forward_support (J := J) hc (Nat.zero_add q) hx
    exact ⟨_,z,ey,hz⟩
  choose x z hx hz using rep
  let d (u : s) := action (π g.ringMap J q) ⊤ (z u)
  let E := Submodule.span (constants B ⊤) (Set.range d)
  have hE : ∀ v ∈ s ∪ m.D.disk i le_rfl, InSpan g J R k E v := by
    intro v hv
    rcases hv with hv | ⟨y,⟨_,hy⟩,rfl⟩
    · let u : s := ⟨v,hv⟩
      exact ⟨x u,z u,hx u,hz u,Submodule.subset_span ⟨u,rfl⟩⟩
    · simp only [trim_id]
      exact InSpan.boundary hc _ ((m.boundaries i C.sD _).mp ⟨y,hy,rfl⟩)
  let _ := hs.fintype
  refine ⟨_,Set.finite_range d,?_⟩
  intro t
  obtain ⟨y,hy,hy'⟩ := Link.backward (J := J) hg (Nat.zero_add q) t
  change Co M C.Γ ⊤ C.l (q+1) at y
  obtain ⟨a,ha⟩ := R.lift C.e.le C.sG (Nat.succ_pos _) y
  obtain ⟨v,hv,ev⟩ := (m.cycles le_rfl C.sG a).mpr (by rw [ha]; exact hy)
  have h' := hy'.restrict i le_rfl
  rw [rst_id] at h'
  apply (InSpan.span sm b hc hE (h v hv)).mem hc
  rw [ev,R.out_trim C.e.le i,ha]
  exact h'

omit [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X] in
theorem supported {U : Opens X} (hz : IsClosed Z)
    (hm : ZeroOn M ⟨Zᶜ,hz.isOpen_compl⟩) (hu : Z ⊆ U) : Supports M U := by
  refine ⟨_,top_unique ?_,hm⟩
  intro x _
  by_cases hx : x ∈ Z
  · exact Or.inl (hu hx)
  · exact Or.inr hx

include sm in
theorem compact_support [Subsingleton Y] [Nonempty Y] (a : Atlas A) (b : B.Calculus)
    (hM : Coherent A.R M) (hz : IsCompact Z)
    (hm : ZeroOn M ⟨Zᶜ,hz.isClosed.isOpen_compl⟩) (q : ℕ) :
    Coherent B.R (((direct g.ringMap).rightDerived q).obj M) := by
  let J := injectiveResolution M
  obtain ⟨C⟩ := six a hz
  let p : Y := Classical.arbitrary Y
  apply coherent_via_iso (Cech.iso g.ringMap J q)
  apply point_coherent (point_field b p)
  obtain ⟨s,hs,h⟩ := finite_sections sm g J b hM C (supported hz.isClosed hm C.cover) q
  refine ⟨s,hs,?_⟩
  intro w
  obtain ⟨V,j,hv,t,ht⟩ := lift_class g.ringMap J q w p trivial
  obtain rfl := (point_top hv).symm
  rw [rst_id] at ht
  rw [← ht]
  exact const_span (h t)

omit [LocallyCompactSpace X] in
include sm in
theorem coherent [CompactSpace X] [Subsingleton Y] [Nonempty Y] (a : Atlas A) (b : B.Calculus)
    (hM : Coherent A.R M) (q : ℕ) :
    Coherent B.R (((direct g.ringMap).rightDerived q).obj M) :=
  compact_support sm g a b hM isCompact_univ
    (fun i s => empty_eq _ (fun _ hx => (i hx : _ ∉ Set.univ) trivial) s _) q

end Oka.Grauert.Blocks
