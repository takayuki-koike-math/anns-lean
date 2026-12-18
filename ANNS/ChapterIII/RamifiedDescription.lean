module

public import ANNS.ChapterIII.ExceptionalSet

/-! # ANNS III.2.43. The ramified and unramified conclusions for a representative of the analytic germ -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

set_option synthInstance.maxHeartbeats 240000
namespace ANNS.ChapterIII.Parametrization
open Filter Set
open scoped Topology Classical
open Oka Oka.Second Oka.FiniteMap Oka.HolGerm Oka.Weak Oka.Third

variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Z T : Set V} {π : V → B} {a : V} {t : V → ℂ}
    {n m k : ℕ} {c : Fin (k+1) → B → ℂ} {d : B → ℂ} {J : B × ℂ → V}

open ComplexGeometry ComplexGeometry.Atlas ComplexGeometry.Atlas.Ramification TopologicalSpace

namespace Parametrized

variable {U : Set (Space m)} {A : Set (Space n)} {f : Space n → Space m}
    {d : Space m → ℂ} {q : ℕ} (h : Parametrized f A U d q)

abbrev regularMap (f : Space n → Space m) (A : Set (Space n)) (U : Set (Space m))
    (d : Space m → ℂ) := projectOver f A (away U d)

def fibreEquiv {p : Space m} (hp : p ∈ away U d) :
    (regularMap f A U d ⁻¹' {p}) ≃ Points f A p where
  toFun z := ⟨z.val.val,z.val.property.1,z.property⟩
  invFun z := ⟨⟨z.val,z.property.1,by rw [z.property.2]; exact hp⟩,z.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

include h in
theorem sheets : Sheets (regularMap f A U d) (away U d) q := by
  intro p hp
  let e := fibreEquiv (f := f) (A := A) hp
  let : Finite (Points f A p) := (h.data.finite p hp.1).finite
  exact ⟨Finite.of_injective _ e.injective,(Nat.card_congr e).trans (h.degree p hp)⟩

include h in
theorem unramified :
    ∃ C : Atlas (overSet f A (away U d)), IsComplexManifold C.object ∧
      PureDim C.object m ∧ C.Embedding (plain n) Subtype.val ∧
      UnramifiedOn C (plain m) (regularMap f A U d) (away U d) ∧
        Sheets (regularMap f A U d) (away U d) q :=
  ⟨h.regular.atlas,h.regular.manifold,h.regular.pure_dimension,h.regular.embedding,
    h.regular.unramified,h.sheets⟩

theorem local_sheets (p : Space m) (hp : p ∈ away U d) :
    ∃ W : Opens (Space m), p ∈ W ∧ (W : Set (Space m)) ⊆ away U d ∧
      ∀ D : Opens (Space m), D ≤ W → HolomorphicSheets h.regular.atlas (plain m)
        (regularMap f A U d) D (regularMap f A U d ⁻¹' {p}) :=
  h.regular.unramified.sheets p hp

def toBase (h : Parametrized f A U d q) (z : A) : h.base := ⟨f z,h.maps z.property⟩

theorem finite_map : IsProperMap h.toBase ∧ Function.Surjective h.toBase ∧
    ∀ p : h.base, (h.toBase ⁻¹' {p}).Finite ∧ (h.toBase ⁻¹' {p}).ncard ≤ q := by
  refine ⟨h.finite.proper,h.surjective,fun p ↦ ?_⟩
  let e : (h.toBase ⁻¹' {p}) ≃ Points f A p.val :=
    ⟨fun z ↦ ⟨z.val,z.val.property,congrArg Subtype.val (show h.toBase z.val = p from z.property)⟩,
      fun z ↦ ⟨⟨z.val,z.property.1⟩,Subtype.ext z.property.2⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩
  let : Finite (Points f A p.val) := (h.data.finite _ p.property).finite
  exact ⟨Finite.of_injective _ e.injective,(Nat.card_congr e).le.trans (h.bound _ p.property)⟩

end Parametrized

end ANNS.ChapterIII.Parametrization
