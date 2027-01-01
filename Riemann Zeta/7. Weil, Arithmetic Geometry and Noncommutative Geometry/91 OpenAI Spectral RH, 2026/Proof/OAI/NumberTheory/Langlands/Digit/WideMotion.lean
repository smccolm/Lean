-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.BLine.Fronds
public import OAI.NumberTheory.Langlands.Digit.Moves

/-! # Additional ordinary motions

For Paper 1 realization:T:Jensen. `ShowsWith` remembers side and
a passive-grade displacement bound; this bound is automatic for
rows and for generators as in §realization:T.

`BranchMovesOn`: the asymptotic hypothesis, limiting colength
harmonic and rank variation controlled on small disk fronds.
No continuity assumption.

`WideMovesOn`: union with the equicontinuous hypothesis
`OMovesOn`. We also use an interim continuity-qualified version
(`Quiet`) for transporting systems of solutions until
continuity has been established for all motions.
 -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Digit


open Set Filter BLine Topology

/-- End in the construction of wide motion. See `Digit.scaled_spread`, `Digit.ShowsWith.mono`. -/
inductive End where
  | left
  | right

/-- Construction for wide motion in terms of `Digit.End`, `Digit.End.sign.match_1`. -/
def End.sign : End → ℝ
  | .left => 1
  | .right => -1

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable {D : Type} [AddCommGroup D]
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
local notation "I" => Ioc (-logP p) 0

/-- Diameter bound in the squared digit metric. -/
def Spread (V : Set (BLine K)) (U : K → DShell p D) (B : ℝ) : Prop :=
  ∀ z, pt z ∈ V → ∀ y, pt y ∈ V → (physical p D).dSq (U z) (U y) ≤ B

variable (S V)

/-- Shows with in the construction of wide motion. See `Digit.shows_pair`, `Digit.scaled_spread`. -/
inductive ShowsWith (U : K → DShell p D) (h k : ℝ) : End → ℝ → Prop where
  | fst {E : Type} [AddCommGroup E] [Finite E] [PPower p E] {B : ℝ}
      (X : DShell p (D × E))
      (e : ℝ → K → DA p (D × E) ≃ₗ[A] DA p (D × E))
      (hX : IsShell X) (hb : BetweenOn h k X (-logP p) 0) (he : IsoOn S V e)
      (eqn : ∀ z, pt z ∈ V → EqOn (U z) (left (twist (fun u => e u z) X)) I)
      (spread : Spread V (fun z => right (twist (fun u => e u z) X)) B) :
      ShowsWith U h k .left B
  | snd {E : Type} [AddCommGroup E] [Finite E] [PPower p E] {B : ℝ}
      (X : DShell p (E × D))
      (e : ℝ → K → DA p (E × D) ≃ₗ[A] DA p (E × D))
      (hX : IsShell X) (hb : BetweenOn h k X (-logP p) 0) (he : IsoOn S V e)
      (eqn : ∀ z, pt z ∈ V → EqOn (U z) (right (twist (fun u => e u z) X)) I)
      (spread : Spread V (fun z => left (twist (fun u => e u z) X)) B) :
      ShowsWith U h k .right B

variable {S V}

theorem ShowsWith.showsOn {U : K → DShell p D} {h k : ℝ} {e B}
    (w : ShowsWith S V U h k e B) : ShowsOn S V U h k := by
  cases w with
  | fst _ _ a b c d => exact .fst _ _ a b c d
  | snd _ _ a b c d => exact .snd _ _ a b c d

variable {L : ℕ → Type} [∀ i, AddCommGroup (L i)]

/-- Conditions for wide motion with fields `shows`, `harm`. See `Digit.BranchMovesOn.quick_cost`, `Digit.BranchMovesOn.quick_rank`. -/
structure BranchMovesOn (s : Scale) (S : Study K) (V : Set (BLine K)) (U : K → OShell p L) :
    Prop where
  shows : ∃ (h k : ℝ) (e : End) (B : ℝ), ∀ᶠ i in s.l,
    ShowsWith S V (fun z => U z i) (s.n i * h) (s.n i * k) e ((s.n i : ℝ)^3 * s.M i * B)
  harm : HarmOn V (fun z => (s.geom p L).cost (U z))
  fronds : ∀ z, pt z ∈ V → ∀ᶠ d in buds z, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.l,
    ∀ᶠ y in d.fronds,
    (physical p (L i)).rank (U y i) (U z i) / ((s.n i : ℝ)^2 * s.M i) ≤ ε

/-- In wide motion, `WideMovesOn` denotes `OMovesOn s S V U ∨ BranchMovesOn s S V U`. See `Digit.WideMovesOn.quick`, `Digit.WideMovesOn.shows`. -/
def WideMovesOn (s : Scale) (S : Study K) (V : Set (BLine K)) (U : K → OShell p L) : Prop :=
  OMovesOn s S V U ∨ BranchMovesOn s S V U

/-- In wide motion, `Quiet` denotes `∀ z, pt z ∈ V → ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 z, (s.geom p L).dSq (U y) (U z) < ε`. -/
def Quiet (s : Scale) (V : Set (BLine K)) (U : K → OShell p L) : Prop :=
  ∀ z, pt z ∈ V → ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 z, (s.geom p L).dSq (U y) (U z) < ε

theorem WideMovesOn.shows {s : Scale} {U : K → OShell p L}
    (w : WideMovesOn s S V U) :
    ∃ h k : ℝ, ∀ᶠ i in s.l, ShowsOn S V (fun z => U z i) (s.n i * h) (s.n i * k) := by
  rcases w with w|w
  · exact w.shows
  obtain ⟨h,k,_,_,wk⟩ := w.shows
  exact ⟨h,k,wk.mono fun _ hi => hi.showsOn⟩

end OAI.NumberTheory.Langlands.Digit
