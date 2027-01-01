-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FinPlace.OverPrime

/-! The index type of finite places over a rational prime. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable (F : Type) [Field F] [NumberField F] (p : Nat.Primes)

/-- In above prime, `AbovePrime` denotes `{v : FinPlace F // v.p = p}`. See `PlaceTower.Path.emb_finite`, `frobLaw`. -/
abbrev AbovePrime := {v : FinPlace F // v.p = p}

instance : Fintype (AbovePrime F p) := (FinPlace.finite_over F p).fintype

instance (v : AbovePrime F p) : Fact (v.1.p.val = p.val) :=
  ⟨congrArg Subtype.val v.property⟩

end OAI.NumberTheory.Langlands
