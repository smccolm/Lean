-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Test
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Receiver
public import OAI.NumberTheory.Langlands.MeanBasic
public import OAI.NumberTheory.Langlands.PrimeFact

/-!
# Sensor comparison: arithmetic samples

The aggregate price (`price`) is a sup over the samples, *without* completing or
passing to full-measure sets. Local averages (`av`) use means. The distinction is
important.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF

/-- Sampling setup, with compatible embeddings. -/
structure Samples (N : Type) where
  /-- Field of `Samples` with type `Nat.Primes → Type`. See `ArithmeticIntersections.Measurements.PF.Samples.av_eq`, `ArithmeticIntersections.Measurements.PF.Samples.av_le`. -/
  sample : Nat.Primes → Type
  /-- Field of `Samples` with type `∀ p : Nat.Primes, sample p → LocalScene p N`. See `ArithmeticIntersections.Measurements.PF.Samples.av_eq`, `ArithmeticIntersections.Measurements.PF.Samples.av_le`. -/
  loc : ∀ p : Nat.Primes, sample p → LocalScene p N
  /-- Field of `Samples` with type `∀ p : Nat.Primes, sample p → (AlgClosure ℚ →+* QpBar p)`. See `ArithmeticIntersections.Measurements.Entropy.Comparison.Photo.letter_map`, `ArithmeticIntersections.Measurements.PF.Samples.sensor`. -/
  emb : ∀ p : Nat.Primes, sample p → (AlgClosure ℚ →+* QpBar p)
  /-- Field of `Samples` with type `∀ p, Mean (sample p)`. See `ArithmeticIntersections.Measurements.PF.Samples.av_eq`, `ArithmeticIntersections.Measurements.PF.Samples.upper_eq`. -/
  mean : ∀ p, Mean (sample p)

variable {N L M I J W : Type}

/-- Replace by 0 if outside unit ball. -/
def letter {p : ℕ} [Fact p.Prime] (x : QpBar p) : unitBall (Cp p) :=
  if h : ‖x‖ ≤ 1 then ⟨algebraMap _ _ x, show ‖_‖ ≤ 1 from
    (norm_algebraMap' ..).trans_le h⟩ else 0

theorem val_letter {p : ℕ} [Fact p.Prime] {x : QpBar p} (h : ‖x‖ ≤ 1) :
    (letter x : Cp p) = algebraMap _ _ x := by rw [letter, dite_eq_left h]

/-- Test a family of readings, with records, all on the same alphabet.
Centered in an apartment; see also `Samples.vert`. -/
def sense [VerticalSystem] [Nontrivial N] {p : ℕ} [Fact p.Prime]
    (c : LocalScene p N) [Finite L]
    (a : Apt N) (y : I → L → QpBar p) (w : W → Plane) (f : I → Plane → ℝ) :
    State c.D.data L :=
  (⨆ j, c.D.record (a.site (w j)) id) ⊔
    (⨆ i, c.test a 0 (Reading.physical (letter ∘ y i)) (f i))

namespace Samples

variable (B : Samples N)

/-- One measurement probe per sample. Use `B.price x`, `B.pull f x`, etc. -/
abbrev Pack (L : Type) [Finite L] :=
  ∀ p x, Probe (B.loc p x).D.data L

variable [Finite L] [Finite M]

/-- In samples, `pull` denotes `fun p i => (x p i).pull f`. See `ArithmeticIntersections.Measurements.PF.Samples.av_prod`, `ArithmeticIntersections.Measurements.PF.Samples.pull_id`. -/
def pull (f : M → L) (x : B.Pack L) : B.Pack M :=
  fun p i => (x p i).pull f

/-- In samples, `push` denotes `fun p i => (x p i).push f`. See `ArithmeticIntersections.Measurements.PF.Samples.av_push`, `ArithmeticIntersections.Measurements.PF.Samples.push_id`. -/
def push (f : L → M) (x : B.Pack L) : B.Pack M :=
  fun p i => (x p i).push f

/-- In samples, `vert` denotes `fun p i => (B.loc p i).D.vert u (x p i)`. See `ArithmeticIntersections.Measurements.PF.Samples.av_vert`, `ArithmeticIntersections.Measurements.PF.Samples.vert_mul`. -/
def vert (u : ℝ) (x : B.Pack L) : B.Pack L :=
  fun p i => (B.loc p i).D.vert u (x p i)

/-- In samples, `shift` denotes `fun p i => (x p i).shift c`. See `ArithmeticIntersections.Measurements.PF.Samples.av_shift`, `ArithmeticIntersections.Measurements.PF.Samples.mul_shift`. -/
def shift (x : B.Pack L) (c : EReal) : B.Pack L :=
  fun p i => (x p i).shift c

/-- In samples, `score` denotes `fun p i => (B.loc p i).D.score b f s`. See `ArithmeticIntersections.Measurements.PF.Samples.score_add`, `ArithmeticIntersections.Measurements.PF.Samples.pull_score`. -/
def score (b : Book N) (f : L → M) (s : M → ℝ) : B.Pack L :=
  fun p i => (B.loc p i).D.score b f s

/-- In samples, `record` denotes `B.score b f 0`. See `ArithmeticIntersections.Measurements.PF.Samples.record_mul_score`, `ArithmeticIntersections.Measurements.PF.Samples.sensor_mul_record`. -/
def record (b : Book N) (f : L → M) : B.Pack L :=
  B.score b f 0

/-- Splice, using the samples at p from pack p. -/
def mix (x : Nat.Primes → B.Pack L) : B.Pack L :=
  fun p => x p p

/-- In samples, `Blend` denotes `∀ p i, (B.loc p i).D.Blend w (x p i) (fun j => y j p i)`. See `ArithmeticIntersections.Measurements.PF.Samples.Blend.mul`, `ArithmeticIntersections.Measurements.PF.Samples.blend_one`. -/
def Blend (w : Weight I) (x : B.Pack L) (y : I → B.Pack L) : Prop :=
  ∀ p i, (B.loc p i).D.Blend w (x p i) (fun j => y j p i)

/-- Construction for samples used in `ArithmeticIntersections.Measurements.PF.Samples.sensor_mul_record`, `ArithmeticIntersections.Measurements.PF.listen_model`. -/
def sensor [VerticalSystem] [Nontrivial N]
    (a : Apt N) (y : I → L → AlgClosure ℚ) (r : Receiver I J) (u : ℝ) (v : I → ℝ) :
    B.Pack L :=
  fun p i => (sense (B.loc p i) a (fun j l => B.emb p i (y j l))
    (fun z : r.w => u • (z : Plane)) (fun j q => u * r.f j q + v j)).val

/-- Generic price. -/
def price (x : B.Pack L) : EReal :=
  ⨆ p, ⨆ i, (x p i).price

theorem price_le {x : B.Pack L} {c : EReal} (h : ∀ p i, (x p i).price ≤ c) :
    B.price x ≤ c :=
  iSup_le fun p => iSup_le (h p)

theorem le_price (x : B.Pack L) (p i) : (x p i).price ≤ B.price x :=
  le_iSup₂_of_le p i le_rfl

/-- Upper mean. -/
abbrev upper (p) (f : B.sample p → EReal) : EReal :=
  ⨅ (g : B.sample p → ℝ) (_ : HasBound g) (_ : ∀ i, f i ≤ g i), (B.mean p g : EReal)

/-- Mean local price at a finite prime. -/
def av (p : Nat.Primes) (x : B.Pack L) : EReal :=
  B.upper p (fun i => (x p i).price)

end Samples
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
