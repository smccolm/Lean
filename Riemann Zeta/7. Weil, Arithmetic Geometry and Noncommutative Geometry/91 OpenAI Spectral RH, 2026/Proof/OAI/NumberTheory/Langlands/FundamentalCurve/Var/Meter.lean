-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Scene
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.TwoTier
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.MatrixDefs
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Measurement of scenes

Profiles (charge, query column q at source of plug) control section ranks.
Their laws use mixed-volume matrices. We use shifted diagonal throughout.
For single vertices diagonal = 1 + charge, where effective width k=1+a·charge.
For spread plugs charge zero; upon expansion each leaf has width 1.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac

/-- Data for meter with fields `code`, `map`. See `FundamentalCurve.Var.covers_full`, `FundamentalCurve.Var.Build.check_pass`. -/
structure Check {N : Ac.{0}} (X : N) where
  /-- Field of `Check` with type `N`. See `FundamentalCurve.Var.Facet.crop`, `FundamentalCurve.Var.covers_full`. -/
  code : N
  /-- Field of `Check` with type `Mor X code`. See `FundamentalCurve.Var.covers_full`, `FundamentalCurve.Var.Build.kernel`. -/
  map : Mor X code

/-- In meter, `batch` denotes `⟨_, s.map fun i => (c i).map⟩`. See `FundamentalCurve.Var.Meter.batch`. -/
def Check.batch {N : Ac.{0}} [Tensor N] {s : Shape} {X : s.pos → N}
    (c : ∀ i, Check (X i)) : Check (s.eval X) :=
  ⟨_, s.map fun i => (c i).map⟩

/-- In meter, `rows` denotes `m.A.pos ⊕ m.pins.pos`. See `FundamentalCurve.Var.Machine.bijective_take`, `FundamentalCurve.Var.Build.rel`. -/
abbrev Machine.rows {N : Ac.{0}} {P : Palette N} (m : Machine P) :=
  m.A.pos ⊕ m.pins.pos

variable {N : Ac.{0}} [Abel N] [Tensor N]
variable {M : ModeAlg} {P : Palette N}

/-- Mixed measurement data and exits to checks on portions. -/
structure Meter (M : ModeAlg) (P : Palette N) where
  /-- Field of `Meter` with type `MatrixVolume.Volume M.n`. See `FundamentalCurve.Var.Meter.Sound.rk_take`, `FundamentalCurve.Var.Facet.invoice`. -/
  V : MatrixVolume.Volume M.n
  /-- Field of `Meter` with type `P.Stamp → Bool`. See `FundamentalCurve.Var.Meter.flags_all`, `FundamentalCurve.Var.Meter.Sound.rk_core`. -/
  spread : P.Stamp → Bool
  /-- Field of `Meter` with type `P.Stamp → ℝ`. See `FundamentalCurve.Var.Meter.diag_leaf`, `FundamentalCurve.Var.Meter.diag_apply`. -/
  charge : P.Stamp → ℝ
  /-- Amplification factor. -/
  bonus : P.Stamp → ℝ
  /-- Field of `Meter` with type `(x : P.Stamp) → M.Rect (P.src x).pos Unit`. See `FundamentalCurve.Var.Build.query_refl`, `FundamentalCurve.Var.Meter.query`. -/
  q : (x : P.Stamp) → M.Rect (P.src x).pos Unit
  /-- For spreads. -/
  split (x : P.Stamp) (r : M.Sq Unit) : Check (P.pay x)
  /-- For individuals. -/
  window (x : P.Stamp) (t u : ℝ) : Check (P.pay x)
  /-- Includes spread and all fixed queries, but not necessarily mobile. -/
  Static : P.Stamp → Prop

namespace Meter

variable (L : Meter M P)
variable {A : Shape}

/-- In meter, `query` denotes `M.entry x.hook * L.q x.stamp`. See `FundamentalCurve.Var.Meter.query_plug`, `FundamentalCurve.Var.Meter.queries_leaf`. -/
def query (x : Plug P A) : M.Rect A.pos Unit := M.entry x.hook * L.q x.stamp

/-- In meter, `queries` denotes `Matrix.of fun i j => L.query (p.lab j) i ()`. See `FundamentalCurve.Var.Meter.base_hop`, `FundamentalCurve.Var.Meter.sheet_eq`. -/
def queries (p : Loom P A) : M.Rect A.pos p.pos :=
  Matrix.of fun i j => L.query (p.lab j) i ()

/-- In meter, `bonuses` denotes `∏ j, L.bonus (p.lab j).stamp`. See `FundamentalCurve.Var.Meter.bonuses_hop`, `FundamentalCurve.Var.Meter.bonuses_iso`. -/
def bonuses (p : Loom P A) : ℝ := ∏ j, L.bonus (p.lab j).stamp

open Classical in
/-- In meter, `diag` denotes `1 + Matrix.diagonal fun i => L.charge (p.lab i).stamp • 1`. See `FundamentalCurve.Var.Meter.diag_emb`, `FundamentalCurve.Var.Meter.diag_hop`. -/
def diag (p : Loom P A) : M.Sq p.pos :=
  1 + Matrix.diagonal fun i => L.charge (p.lab i).stamp • 1

open Classical in
/-- In meter, `sheet` denotes `M.attach 1 (L.queries m.pins) (L.diag m.pins)`. See `FundamentalCurve.Var.Meter.sheet_eq`, `FundamentalCurve.Var.Meter.cull_take`. -/
def sheet (m : Machine P) : M.Sq m.rows :=
  M.attach 1 (L.queries m.pins) (L.diag m.pins)

/-- In meter, `flags` denotes `Sum.elim (fun _ => true) (fun i => L.spread (m.pins.lab i).stamp)`. See `FundamentalCurve.Var.Meter.flags_all`, `FundamentalCurve.Var.Meter.flags_hop`. -/
def flags (m : Machine P) : m.rows → Bool :=
  Sum.elim (fun _ => true) (fun i => L.spread (m.pins.lab i).stamp)

/-- In meter, `static` denotes `∀ i, L.Static (m.pins.lab i).stamp`. See `FundamentalCurve.Var.Facet.run`, `FundamentalCurve.Var.Build.kernel`. -/
def static (m : Machine P) : Prop := ∀ i, L.Static (m.pins.lab i).stamp

end Meter

open Classical in
/-- In meter, `Ripe` denotes `M.PD r ∧ M.PSD (1 - r)`. See `FundamentalCurve.Var.ripe_of_resp`, `FundamentalCurve.Var.Build.bounded`. -/
def Ripe (M : ModeAlg) (r : M.Sq Unit) : Prop :=
  M.PD r ∧ M.PSD (1 - r)

/-- In meter, `Portion` denotes `(M.Sq Unit) ⊕ (ℝ × ℝ)`. See `FundamentalCurve.Var.Arc.ride`, `FundamentalCurve.Var.Facet.run`. -/
abbrev Portion (M : ModeAlg) := (M.Sq Unit) ⊕ (ℝ × ℝ)

/-- Construction for meter used in `FundamentalCurve.Var.Build.Stamp.due`, `FundamentalCurve.Var.Meter.amount`. -/
def Portion.size (u : Portion M) (n i : ℕ) : ℝ :=
  match u with
  | .inl r => MatrixVolume.exitLength M.a (M.strip r) n i
  | .inr (t,v) => v - t

namespace Meter
variable (L : Meter M P)

/-- Construction for meter used in `FundamentalCurve.Var.Facet.len_batch`, `FundamentalCurve.Var.Build.check_pass`. -/
def check (x : P.Stamp) : Portion M → Check (P.pay x)
  | .inl r => L.split x r
  | .inr (t,v) => L.window x t v

variable [Measured N]

/-- Construction for meter used in `FundamentalCurve.Var.Facet.run`, `FundamentalCurve.Var.Facet.crop`. -/
def InRange (x : P.Stamp) : Portion M → Prop
  | .inl r => L.spread x = true ∧ Ripe M r
  | .inr (t,v) => L.spread x = false ∧ 0 ≤ t ∧ t ≤ v ∧ v ≤ len N (P.pay x)

/-- In meter, `batch` denotes `Check.batch fun i => L.check _ (u i)`. See `FundamentalCurve.Var.Meter.pay_bound`, `FundamentalCurve.Var.Meter.pay_swing`. -/
def batch {A : Shape} (c : Loom P A) (u : c.pos → Portion M) : Check (cash c) :=
  Check.batch fun i => L.check _ (u i)

end Meter

namespace Meter

open MatrixVolume
variable (L : Meter M P)

/-- Full leaf system after spread expansion count n. -/
abbrev Fringe (m : Machine P) (n : ℕ) := Copies (counts (L.flags m) n)

/-- In meter, `sheetAt` denotes `leaves M.a (counts (L.flags m) n) (M.strip (L.sheet m))`. See `FundamentalCurve.Var.Build.sheetAt`, `FundamentalCurve.Var.Facet.invoice`. -/
def sheetAt (m : Machine P) (n : ℕ) : Sq M.n (L.Fringe m n) :=
  leaves M.a (counts (L.flags m) n) (M.strip (L.sheet m))

variable (m : Machine P) (c : Loom P m.A)

/-- A leaf of (m,c) at which to pay out. -/
def Paid (n : ℕ) (x : L.Fringe (m.take c) n) : Prop :=
  ∃ i, x.1 = .inr (.inr i)

/-- In meter, `amount` denotes `Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun j => (u j).size n x.2.val)) x.1`. See `FundamentalCurve.Var.Facet.scan`, `FundamentalCurve.Var.Meter.Invoice`. -/
def amount (u : c.pos → Portion M) (n : ℕ) (x : L.Fringe (m.take c) n) : ℝ :=
  Sum.elim (fun _ => 0)
    (Sum.elim (fun _ => 0) (fun j => (u j).size n x.2.val)) x.1

open Classical in
/-- Lose at most b in rank when paying out pins c, by
some order (last first) of their leaves. Amplifiers excluded in accounting.
-/
def Invoice (u : c.pos → Portion M) (b : ℝ) (n : ℕ) : Prop :=
  ∃ (k : ℕ) (e : Fin k ↪ L.Fringe (m.take c) n),
    (∀ x, x ∈ Set.range e ↔ L.Paid m c n x) ∧
    let D := L.sheetAt (m.take c) n
    let w := L.amount m c u n
    (∑ j,
      let F : Sq M.n (KeptBy e j) :=
        bump M.a (D.submatrix Subtype.val Subtype.val)
          ⟨e j, fun _ h => (e.injective h.symm).le⟩ (-w (e j))
      (∏ i ∈ Finset.univ with j < i, w (e i)) * L.V.v F) ≤ b

end Meter

variable [Measured N]

namespace Meter
variable (L : Meter M P)

/-- Single spread with prescribed query, with optional attached passive bonus.
Payout splits as fresh × E, and in every scene-ending placement
the passive E remains untouched. -/
def Attached (S : Scene P) (x : P.Stamp) (E : N) : Prop :=
  ∃ (Y : N) (t : IsoA (P.pay x) (Y ⊗ₒ E)),
  ∀ (m : Machine P) (f : (P.src x).pos ↪ m.A.pos),
    ∃ U : Sb (m.amb ⊗ₒ Y),
      (m.amb ◁ₐ t.hom).push (S.link m (.leaf ⟨x,f⟩)) =
      wing U (⊤ : Sb E)

open MatrixVolume Filter

/-- Conditions for meter with fields including `laws`, `scene`. See `FundamentalCurve.Var.Meter.initial_len`, `FundamentalCurve.Var.Meter.Sound.rk_core`. -/
structure Sound (S : Scene P) : Prop where
  laws : Laws M.A M.a L.V
  scene : S.Sound
  meet : S.Meet
  bonus (x) : 0 < L.bonus x
  isSpread {x} : L.spread x = true →
    L.charge x = 0 ∧ len N (P.pay x) = L.bonus x ∧ L.Static x
  split {x r} : L.spread x = true → Ripe M r →
    len N (L.split x r).code = M.det r * L.bonus x
  individual {x} : L.spread x = false → L.bonus x = 1
  window {x a b} : L.InRange x (.inr (a,b)) →
    len N (L.window x a b).code = b - a ∧ (L.window x a b).map.Epic
  nested {x a b s t} : L.InRange x (.inr (a,b)) →
    a ≤ s → s ≤ t → t ≤ b →
    ∃ f, (L.window x a b).map ≫ₐ f = (L.window x s t).map
  realize {A : Shape} (q : M.Rect A.pos Unit) (E : N) : 0 < len N E →
    ∃ x : Plug P A, L.spread x.stamp = true ∧ L.query x = q ∧
      L.bonus x.stamp = len N E ∧ Attached S x.stamp E
  rank (m : Machine P) :
    rk (S.rel m) =
      L.bonuses m.pins * L.V.mix M.a (L.flags m) (M.strip (L.sheet m))

  kernel {m : Machine P} {c : Loom P m.A} {u : c.pos → Portion M} {b : ℝ} :
    L.static (m.take c) →
    (∀ i, L.InRange (c.lab i).stamp (u i)) →
    (∀ i t v, u i = .inr (t,v) → t < v) →
    (∀ᶠ n in atTop, L.Invoice m c u b n) →
    rk (S.link m c ⊓ (m.amb ◁ₐ (L.batch c u).map).pull ⊥)
      ≤ L.bonuses (m.take c).pins * b

end Meter
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
