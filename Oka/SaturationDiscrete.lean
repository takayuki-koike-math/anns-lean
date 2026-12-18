module

public import Oka.SaturationDetection

/-! Increasing countable unions of saturated modules are detected by jets on closed discrete sets. For finitely generated stages it suffices to assume the Stein hypotheses. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Saturation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule JetInterpolation
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E Z : Set Y} {p y : Y} {U V W : Opens Y}
variable (P Q : Submodule (Coeff S ⊤) (Sec M ⊤)) (K L : M.Submodule)
variable (s : Sec M ⊤) (F : ℕ → Submodule (Coeff S ⊤) (Sec M ⊤)) (m : Monotone F)
variable (b : Atlas B) (hM : Coherent S M)

def CountablyGenerated : Prop := ∃ G : Set (Sec M ⊤), G.Countable ∧ Submodule.span (Coeff S ⊤) G = P

theorem exhaust (q : CountablyGenerated P) :
    ∃ G : ℕ → Submodule (Coeff S ⊤) (Sec M ⊤), Monotone G ∧ (∀ n, (G n).FG) ∧ P = ⨆ i, G i := by
  obtain ⟨G,hG,rfl⟩ := q
  obtain ⟨v,e⟩ := (hG.insert (0 : Sec M ⊤)).exists_eq_range (insert_nonempty _ _)
  let L (n : ℕ) := Submodule.span (Coeff S ⊤) (range fun i : Fin n => v i.val)
  have mono : Monotone L := by
    intro k n h
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨i.val,i.isLt.trans_le h⟩,rfl⟩
  have eq : Submodule.span (Coeff S ⊤) G = ⨆ n, L n := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro x hx
      obtain ⟨i,rfl⟩ := (show x ∈ range v by rw [← e]; exact mem_insert_of_mem _ hx)
      exact Submodule.mem_iSup_of_mem (p := L) (i+1)
        (Submodule.subset_span ⟨⟨i,Nat.lt_succ_self i⟩,rfl⟩)
    apply iSup_le
    intro n
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have h : v i.val ∈ insert 0 G := e.symm ▸ mem_range_self i.val
    change v i.val ∈ Submodule.span (Coeff S ⊤) G
    rcases h with h | h
    · rw [h]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span h
  exact ⟨L,mono,fun _ => Submodule.fg_span (finite_range _),eq⟩

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

include b hM m D c

theorem discrete_iff (k : ∀ n, Saturated (F n)) :
    (∀ E : Set Y, Remmert.Isolated E → Approximable D c (⨆ n, F n) s E) ↔
      s ∈ ⨆ n, F n := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := discrete_bound D c s F m b hM h
    rw [show saturate (F n) = F n from k n] at hn
    exact Submodule.mem_iSup_of_mem n hn
  intro h E _
  exact exact_match D c _ _ h E

variable (H : IsStein B) (hs : Coherent S (SheafOfModules.unit S))

omit m in
include H hs in
theorem countable (q : CountablyGenerated P) :
    (∀ E : Set Y, Remmert.Isolated E → Approximable D c P s E) ↔ s ∈ P := by
  obtain ⟨L,mono,f,e⟩ := exhaust P q
  rw [e]
  exact discrete_iff D c s L mono b hM (fun n => fg D c _ b H hM hs (f n))
end Oka.Grauert.Saturation
