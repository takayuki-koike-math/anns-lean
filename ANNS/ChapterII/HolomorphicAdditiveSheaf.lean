module

public import ANNS.ChapterII.AdditiveLocalFunctions
public import ANNS.ChapterII.AnnulusLogarithm

/-! # ANNS Exercise II.2. The holomorphic additive and unit sheaves -/

@[expose] public section
noncomputable section

open ANNS.LineClass ANNS.AlgebraicTopology unitInterval CategoryTheory TopologicalSpace Opposite

namespace ANNS.ChapterII

namespace AnnularExponential

abbrev base := TopCat.of domain
abbrev UnitsAdd := Additive ℂˣ

def point {U : Opens base} (x : U) : ℂ := x.val.val

/-- A representative on the open set. Only the germ at each point of the
open is constrained. Its values outside the open play no role. -/
def representative (A : Type) (p : A → ℂ) : TopCat.PrelocalPredicate (fun _ : base ↦ A) where
  pred {U} f := ∃ g : ℂ → ℂ, ∀ x : U, DifferentiableAt ℂ g (point x) ∧ g (point x) = p (f x)
  res := by
    rintro U V i f ⟨g,hg⟩
    exact ⟨g,fun x ↦ hg ⟨x.val,i.le x.property⟩⟩

def scalar := representative ℂ id

def additive : AddLocal base ℂ where
  toLocalPredicate := scalar.sheafify
  zero_mem U := TopCat.PrelocalPredicate.sheafifyOf
    ⟨fun _ ↦ 0,fun _ ↦ ⟨differentiableAt_const _,rfl⟩⟩
  add_mem hf hg := scalar.sheafify_inductionOn₂' scalar scalar (· + ·) (by
    rintro U V a b ⟨f,h⟩ ⟨g,k⟩
    refine ⟨fun z ↦ f z + g z, fun x ↦ ?_⟩
    obtain ⟨hf,he⟩ := h ⟨x.val,x.property.1⟩
    obtain ⟨hg,hg'⟩ := k ⟨x.val,x.property.2⟩
    exact ⟨hf.add hg,congrArg₂ (· + ·) he hg'⟩) hf hg
  neg_mem hf := scalar.sheafify_inductionOn' Neg.neg (by
    rintro U a ⟨f,h⟩
    exact ⟨fun z ↦ -f z,fun x ↦ ⟨(h x).1.neg,congrArg Neg.neg (h x).2⟩⟩) hf

def unitValue (a : UnitsAdd) : ℂ := a.toMul.val
def unitRep := representative UnitsAdd unitValue

def units : AddLocal base UnitsAdd where
  toLocalPredicate := unitRep.sheafify
  zero_mem U := TopCat.PrelocalPredicate.sheafifyOf
    ⟨fun _ ↦ 1,fun _ ↦ ⟨differentiableAt_const _,rfl⟩⟩
  add_mem hf hg := unitRep.sheafify_inductionOn₂' unitRep unitRep (· + ·) (by
    rintro U V a b ⟨f,h⟩ ⟨g,k⟩
    refine ⟨fun z ↦ f z * g z, fun x ↦ ?_⟩
    obtain ⟨hf,he⟩ := h ⟨x.val,x.property.1⟩
    obtain ⟨hg,hg'⟩ := k ⟨x.val,x.property.2⟩
    exact ⟨hf.mul hg,congrArg₂ (· * ·) he hg'⟩) hf hg
  neg_mem hf := unitRep.sheafify_inductionOn' Neg.neg (by
    rintro U a ⟨f,h⟩
    refine ⟨fun z ↦ (f z)⁻¹,fun x ↦ ⟨(h x).1.inv ?_,?_⟩⟩
    · rw [(h x).2]
      exact (a x).toMul.ne_zero
    · dsimp only
      rw [(h x).2]
      exact (Units.val_inv_eq_inv_val _).symm) hf

end AnnularExponential

end ANNS.ChapterII
