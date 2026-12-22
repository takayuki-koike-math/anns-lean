module

public import ANNS.ChapterIII.LocalSamuelComparison
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Multiset.Replicate

/-! # III.2.72. One free variable in a diagram of initial exponents

The coefficient of the new variable is recorded by the multiplicity of
none. This concerns diagrams and their jet counts, independently of the
analytic question of constructing a compatible presentation. -/

@[expose] public section
noncomputable section
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Adjusted

open Set
open scoped Classical
variable {ι : Type} {k : ℕ}

def forget (s : Multiset (Option ι)) := s.filterMap id

def includeFree (t : Multiset ι) (m : ℕ) : Multiset (Option ι) :=
  t.map some + Multiset.replicate m none

theorem card_include (t : Multiset ι) (m : ℕ) : (includeFree t m).card = t.card + m := by
  simp [includeFree]

theorem forget_include (t : Multiset ι) (m : ℕ) : forget (includeFree t m) = t := by
  have l : (t.map some).filterMap id = t := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons i t ih => simp [ih]
  have r : (Multiset.replicate m (none : Option ι)).filterMap id = 0 := by
    induction m with
    | zero => simp
    | succ m ih => simp [ih]
  rw [forget,includeFree,Multiset.filterMap_add,l,r,add_zero]

theorem decompose (s : Multiset (Option ι)) : ∃ m, includeFree (forget s) m = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,by simp [includeFree,forget]⟩
  | cons i s ih =>
    obtain ⟨m,e⟩ := ih
    cases i with
    | none =>
      refine ⟨m+1,?_⟩
      rw [show forget (none ::ₘ s) = forget s by simp [forget]]
      rw [includeFree,Multiset.replicate_succ,Multiset.add_cons,← includeFree,e]
    | some i =>
      refine ⟨m,?_⟩
      rw [show forget (some i ::ₘ s) = i ::ₘ forget s by simp [forget]]
      rw [includeFree,Multiset.map_cons,Multiset.cons_add,← includeFree,e]

def cylinder (D : Set (Multiset ι)) := forget ⁻¹' D

theorem cylinder_upper {D : Set (Multiset ι)} (u : IsUpperSet D) :
    IsUpperSet (cylinder D) := by
  intro s t e p
  apply u _ p
  obtain ⟨r,rfl⟩ := Multiset.le_iff_exists_add.mp e
  exact Multiset.le_iff_exists_add.mpr ⟨forget r,Multiset.filterMap_add _ _ _⟩

variable (D : Set (Multiset ι))

def fill (k : ℕ) (a : Σ i : Fin (k+1), Positions D i.val) : Positions (cylinder D) k :=
  ⟨⟨includeFree a.2.val.val (k-a.1.val),by
    rw [card_include]
    have h := a.2.val.property
    omega⟩,by
      change forget (includeFree a.2.val.val _) ∈ D
      rw [forget_include]
      exact a.2.property⟩

theorem fill_bijective (k : ℕ) : Function.Bijective (fill D k) := by
  constructor
  · rintro ⟨i,s⟩ ⟨j,t⟩ h
    have f : includeFree s.val.val (k-i.val) = includeFree t.val.val (k-j.val) :=
      congrArg (fun a : Positions (cylinder D) k => a.val.val) h
    have g := congrArg forget f
    rw [forget_include,forget_include] at g
    have e := congrArg Multiset.card f
    rw [card_include,card_include,g] at e
    have ij : i = j := Fin.ext (by omega)
    subst j
    have st : s = t := Subtype.ext (Subtype.ext g)
    rw [st]
  intro s
  obtain ⟨m,e⟩ := decompose s.val.val
  have u := congrArg Multiset.card e
  rw [card_include] at u
  have v := s.val.property
  let i : Fin (k+1) := ⟨k-m,by omega⟩
  let t : Positions D i.val :=
    ⟨⟨forget s.val.val,by change _ ≤ k-m; omega⟩,s.property⟩
  refine ⟨⟨i,t⟩,Subtype.ext (Subtype.ext ?_)⟩
  change includeFree (forget s.val.val) (k-(k-m)) = s.val.val
  rw [show k-(k-m) = m by omega,e]

variable [Fintype ι]

theorem cylinder_counts : counts (cylinder D) = cumul (counts D) := by
  funext k
  have h := Fintype.card_congr (Equiv.ofBijective (fill D k) (fill_bijective D k))
  rw [Fintype.card_sigma] at h
  exact h.symm.trans (Fin.sum_univ_eq_sum_range (counts D) (k+1))

/-- Count monomials outside the initial diagram, in all degrees up to k. -/
def quotientCounts (k : ℕ) := Fintype.card (Cut ι k) - counts D k

theorem quotientCounts_eq : quotientCounts D = counts Dᶜ := by
  funext k
  have h := (Fintype.card_subtype_compl (fun s : Cut ι k => s.val ∈ D)).symm
  unfold quotientCounts counts
  simp only [← Nat.card_eq_fintype_card] at h ⊢
  exact h

theorem quotient_cylinder : quotientCounts (cylinder D) = cumul (quotientCounts D) := by
  rw [quotientCounts_eq,quotientCounts_eq]
  exact cylinder_counts Dᶜ

/-- Connect the count directly to the ANNS jet profile of an ideal. -/
theorem ideal_cylinder {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {α : ℂ →+* A} (w : Axes α ι) (o : MonomialOrder ι) (I : Ideal A) :
    quotientCounts (cylinder (w.diagram o I)) =
      cumul (fun k => Fintype.card (Cut ι k) - profile α I k) := by
  rw [quotient_cylinder,w.profile_eq o I]
  rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Adjusted
