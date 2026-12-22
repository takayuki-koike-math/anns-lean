module

public import ANNS.ChapterIII.MarkedFamily

/-! # ANNS III.2.71–72. Products, sums, and powers without a global choice of generators -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

variable {P Q : System R} {s : ι → Sections R.space U} {t : σ → Sections R.space U}

open scoped Pointwise

theorem Described.mul (a : Described P U s) (b : Described Q U t) :
    Described (fun y => P y * Q y) U (fun ij : ι × σ => s ij.1 * t ij.2) := by
  intro y hy
  dsimp only
  rw [a y hy,b y hy,Ideal.span_mul_span]
  apply congrArg Ideal.span
  ext z
  constructor
  · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨(i,j),map_mul (germAt R hy) _ _⟩
  rintro ⟨⟨i,j⟩,rfl⟩
  exact ⟨_,mem_range_self i,_,mem_range_self j,(map_mul (germAt R hy) _ _).symm⟩

theorem Described.sum (a : Described P U s) (b : Described Q U t) :
    Described (fun y => P y ⊔ Q y) U (Sum.elim s t) := by
  intro y hy
  dsimp only
  rw [a y hy,b y hy,← Ideal.span_union]
  apply congrArg Ideal.span
  ext z
  constructor
  · rintro (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    exact ⟨.inr j,rfl⟩
  rintro ⟨i|j,rfl⟩
  · exact Or.inl (mem_range_self _)
  exact Or.inr (mem_range_self _)

theorem Described.finite [Finite ι] (a : Described P U s) (hx : x ∈ U) :
    ∃ V : Opens R.space, x ∈ V ∧ ∃ (m : ℕ) (v : Fin m → Sections R.space V),
      Described P V v := by
  let _ := Fintype.ofFinite ι
  exact ⟨U,hx,_,_,a.reindex (Fintype.equivFin ι).symm⟩

theorem Local.pair (a : Local P) (b : Local Q) (x : R.space) :
    ∃ U : Opens R.space, x ∈ U ∧ ∃ (n m : ℕ) (s : Fin n → Sections R.space U)
      (t : Fin m → Sections R.space U), Described P U s ∧ Described Q U t := by
  obtain ⟨V,hv,n,s,h⟩ := a x
  obtain ⟨W,hw,m,t,k⟩ := b x
  exact ⟨V ⊓ W,⟨hv,hw⟩,n,m,_,_,h.cut inf_le_left,k.cut inf_le_right⟩

theorem Local.mul (a : Local P) (b : Local Q) : Local fun y => P y * Q y := by
  intro x
  obtain ⟨_,hx,_,_,_,_,h,k⟩ := a.pair b x
  exact (h.mul k).finite hx

theorem Local.sum (a : Local P) (b : Local Q) : Local fun y => P y ⊔ Q y := by
  intro x
  obtain ⟨_,hx,_,_,_,_,h,k⟩ := a.pair b x
  exact (h.sum k).finite hx

theorem local_one : Local (R := R) fun _ => 1 := by
  intro x
  refine ⟨⊤,trivial,1,fun _ => 1,?_⟩
  intro y hy
  simp [Ideal.one_eq_top]

theorem Local.pow (a : Local P) (k : ℕ) : Local fun y => P y ^ k := by
  induction k with
  | zero => simp only [pow_zero]; exact local_one
  | succ k ih => simp only [pow_succ]; exact ih.mul a

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
