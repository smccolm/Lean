-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Cube.Height.LocalDegrees
import GaussianModel.Foundations.Cube.Height.InvariantMean

noncomputable section
namespace GaussianFoundations.Cube
open Filter Matrix Topology Lin.Sub

variable {R J P : Type} [Ring R] [Fintype P] {ι κ : Type} [Fintype ι] [Fintype κ]
  {O : Option P → Subring (RealShiftAlgebra R)} {L : Lin} [Module R L.M] [Acts R L] {c : J → L.Sub Unit}

variable (R c) in
/-- Structure for height with fields `d`. See `Cube.Sums`. -/
structure Obj where
  /-- Parameters of `Obj` shared by the fields that follow. -/
  {ι : Type}
  [fin : Fintype ι]
  /-- Parameters of `Obj` shared by the fields that follow. -/
  {Y : L.Sub ι}
  d : IsDefinableSubspace R c Y

attribute [instance] Obj.fin

instance Obj.setoid : Setoid (Obj R c) where
  r x y := ∃ e : x.ι ≃ y.ι, ∀ v, v ∈ y.Y ↔ (fun i => v (e i)) ∈ x.Y
  iseqv := ⟨fun _ => ⟨.refl _, by simp⟩, fun ⟨e, h⟩ => ⟨e.symm, by simp [h]⟩,
    fun ⟨e, h⟩ ⟨e', h'⟩ => ⟨e.trans e', by simp [h, h']⟩⟩

variable (R c) in
/-- `Quotient (Obj.setoid (R := R) (c := c))`, as used in `Cube.Lengths.exists_height`, `Cube.IsDefinableSubspace.cls`. -/
def Sums := Quotient (Obj.setoid (R := R) (c := c))

/-- `⟦⟨d⟩⟧`, as used in `Cube.Lengths.exists_height`. -/
def IsDefinableSubspace.cls {Y : L.Sub ι} (d : IsDefinableSubspace R c Y) : Sums R c := ⟦⟨d⟩⟧

instance : Add (Sums R c) := ⟨Quotient.map₂ (fun x y => ⟨x.d.prod y.d⟩)
  fun _ _ ⟨e, h⟩ _ _ ⟨e', h'⟩ => ⟨e.sumCongr e', by simp [h, h']⟩⟩

instance : Zero (Sums R c) := ⟨(IsDefinableSubspace.const Empty.elim).cls⟩

instance : AddCommMonoid (Sums R c) where
  add_assoc := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; exact Quotient.sound ⟨.sumAssoc .., by simp [and_assoc]⟩
  add_comm := by rintro ⟨x⟩ ⟨y⟩; exact Quotient.sound ⟨.sumComm .., by simp [and_comm]⟩
  zero_add := by rintro ⟨x⟩; exact Quotient.sound ⟨.emptySum Empty _, by simp⟩
  add_zero := by rintro ⟨x⟩; exact Quotient.sound ⟨.sumEmpty _ Empty, by simp⟩
  nsmul := nsmulRec

theorem const_elim (C : ι → J) (C' : κ → J) :
    (const fun k => c (Sum.elim C C' k)) = (const fun k => c (C k)).prod (const fun k => c (C' k)) := by ext; simp

namespace Lengths
variable [Ranked L] (Λ : Lengths O (ranks R c)) {Y : L.Sub ι} {Z : L.Sub κ} {t : ℝ}

/-- Predicate for height used in `Cube.Lengths.Bd.exact`, `Cube.Lengths.Bd.retract`. -/
def Bd (Y : L.Sub ι) (t : ℝ) : Prop := ∀ m, ∑ p, (ell (Λ.ℓ none) c Y m 1 - ell (Λ.ℓ (some p)) c Y m 1) ≤ t

/-- `∑ p, delta (Λ.ℓ (some p)) c (D p) Y`, as used in `Cube.Lengths.Bd.exact`, `Cube.Lengths.exists_height`. -/
def vol (D : P → ι → ℝ) (Y : L.Sub ι) : ℝ := ∑ p, delta (Λ.ℓ (some p)) c (D p) Y

variable {Λ}

theorem Bd.retract (b : Λ.Bd Z t) (f : Mat κ ι) (g : Mat ι κ) (hf : ∀ x ∈ Z, f.app x ∈ Y)
    (hg : ∀ x ∈ Y, g.app x ∈ Z) (e : ∀ x : ι → R, f.app (g.app x) = x) : Λ.Bd Y t := fun m => by
  classical
  have one : ofMat R f * ofMat R g = 1 := by
    ext i k
    have : act (ofMat R f * ofMat R g) (Pi.single k (1 : R)) i = (Pi.single k 1 : ι → R) i := by simp [e]
    simpa [act_apply, Pi.single_apply, Matrix.one_apply, -act_mul] using this
  have key p := (Λ.isLength p).ell_retract (Y := Y) (Z := Z) (m := m) (n := 1) (k := 1) (ofMat R g)
    (by simpa using hf) (by simpa using hg) one (by simp [rows_ofMat_le]) (by simp [rows_ofMat_le])
  simpa only [key] using b (m.map (lin (ofMat R f)))

theorem Bd.exact (b : Λ.Bd Y t) (d : IsDefinableSubspace R c Y) {f : Matrix κ ι R} {D : P → ι → ℝ} {E : P → κ → ℝ}
    (hf : ∀ p k i, AddMonoidAlgebra.single (E p k - D p i) (f k i) ∈ O (some p)) :
    Λ.Bd ((Y ⊓ kernel f).prod (image f Y)) (t + (Λ.vol D (Y ⊓ kernel f) + Λ.vol E (image f Y) - Λ.vol D Y)) := by
  classical
  refine fun m => ge_of_tendsto (x := 𝓝[>] 0) (f := fun η : ℝ => t + (Λ.vol D (Y ⊓ kernel f) +
    Λ.vol E (image f Y) - Λ.vol D Y) + ∑ _ : P, η) (tendsto_nhdsWithin_of_tendsto_nhds
    (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (eventually_nhdsWithin_of_forall fun η hη => ?_)
  refine le_of_tendsto (tendsto_finsetSum _ fun p _ =>
    ((Λ.isLength none).tendsto_graph d f m).sub ((Λ.isLength (some p)).tendsto_graph d f m)) ?_
  filter_upwards [eventually_all.2 fun p => (Λ.isLength (some p)).det_le d (hf p) hη, eventually_ge_atTop 0] with B h B0
  have h1 := b (up B (rows f) ⊔ Rows.map (graphMap f B) m)
  have h2 := Finset.sum_le_sum (s := .univ) fun p _ => h p
  have h3 := Finset.sum_le_sum (s := .univ) fun (_ : P) _ => (Λ.isLength none).le_ell_zero Λ.linear d f B0
  simp only [vol, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1 h2 ⊢; linarith

variable (Λ)

theorem exists_height : ∃ H : Sums R c →+ ℝ, (∀ a, 0 ≤ H a) ∧
    (∀ (ι : Type) [Fintype ι] (C : ι → J), H (IsDefinableSubspace.const C).cls = 0) ∧
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (Y : L.Sub ι) (d : IsDefinableSubspace R c Y) (f : Matrix κ ι R) (D E),
      (∀ p k i, AddMonoidAlgebra.single (E p k - D p i) (f k i) ∈ O (some p)) →
      Λ.vol D Y - H d.cls ≤ (Λ.vol D (Y ⊓ kernel f) - H (d.ker f).cls) + (Λ.vol E (image f Y) - H (d.image f).cls) := by
  have iso (x y : Obj R c) (e : x ≈ y) {t} (b : Λ.Bd y.Y t) : Λ.Bd x.Y t := by
    obtain ⟨e, h⟩ := e; exact b.retract (.pull e) (.pull e.symm) (by simp [h]) (by simp [h]) (by simp)
  let B : Sums R c → ℝ → Prop := Quotient.lift (fun x => Λ.Bd x.Y) fun x y e =>
    funext fun t => propext ⟨iso _ _ (Setoid.symm e), iso _ _ e⟩
  have mono a z t : B (a + z) t → B z t := by
    obtain ⟨x⟩ := a; obtain ⟨y⟩ := z
    exact fun b : Λ.Bd (x.Y.prod y.Y) t => b.retract (Y := y.Y) .snd .inr (by simp) (by simp) (by simp)
  have exact {ι κ : Type} [Fintype ι] [Fintype κ] {Y : L.Sub ι} (d : IsDefinableSubspace R c Y) (f : Matrix κ ι R)
      {D : P → ι → ℝ} {E : P → κ → ℝ} (hf : ∀ p k i, AddMonoidAlgebra.single (E p k - D p i) (f k i) ∈ O (some p))
      z s (b : B (d.cls + z) s) : B ((d.ker f).cls + (d.image f).cls + z)
        (s + (Λ.vol D (Y ⊓ kernel f) + Λ.vol E (image f Y) - Λ.vol D Y)) := by
    rw [add_right_comm]; obtain ⟨z⟩ := z
    have := Bd.exact (Λ := Λ) (Y := Y.prod z.Y) b (d.prod z.d) (f := fromCols f 0) (D := fun p => Sum.elim (D p) 0)
      (E := E) (by simpa using hf)
    rw [show Y.prod z.Y ⊓ _ = (Y ⊓ kernel f).prod z.Y by ext; simp; tauto,
      show image (fromCols f 0) (Y.prod z.Y) = image f Y from Lin.Sub.ext fun x =>
        ⟨fun ⟨v, h, e⟩ => ⟨_, h.1, by simpa using e⟩, fun ⟨v, h, e⟩ => ⟨Sum.elim v 0, by simpa using h, by simpa using e⟩⟩] at this
    change Λ.Bd (((Y ⊓ kernel f).prod z.Y).prod (image f Y)) _
    convert this using 2
    simp only [vol, (Λ.isLength _).delta_prod d z.d, (Λ.isLength _).delta_prod (d.ker f) z.d, Finset.sum_add_distrib]; ring
  have some {ι κ : Type} [Fintype ι] [Fintype κ] {Y : L.Sub ι} (d : IsDefinableSubspace R c Y) (f : Matrix κ ι R) :
      ∃ t, ∀ z s, B (d.cls + z) s → B ((d.ker f).cls + (d.image f).cls + z) (s + t) := by
    choose e he using fun x : P × κ × ι => (Λ.isLength (some x.1)).bounded (.single 0 (f x.2.1 x.2.2))
    obtain ⟨E, hE⟩ := Finite.exists_le e
    refine ⟨_, exact d f (D := 0) (E := fun _ _ => E) fun p k i => ?_⟩
    simpa [sh] using mul_mem ((Λ.isLength (some p)).sh_mem _ (sub_nonneg.2 (hE (p, k, i)))) (he (p, k, i))
  obtain ⟨H, pos, zero, rule⟩ := Cube.exists_height B {x | ∃ (ι : Type) (_ : Fintype ι) (C : ι → J), x = (IsDefinableSubspace.const C).cls}
    (by rintro _ ⟨ι, _, C, rfl⟩ _ ⟨κ, _, C', rfl⟩
        exact ⟨_, inferInstance, Sum.elim C C', Quotient.sound ⟨.refl _, by simp⟩⟩)
    (by rintro ⟨x⟩ t (b : Λ.Bd x.Y t); simpa [ell, ((Λ.isLength _).isGauge _).zero .rfl] using b 1) mono
    (by rintro _ ⟨ι, _, C, rfl⟩
        change Λ.Bd (const fun k => c (C k)) 0
        intro m; obtain ⟨_, _, f, rfl⟩ := m.exists_of
        simpa only [(Λ.isLength _).ell_const, (Λ.isLength _).len_of] using Λ.defect f C)
    (by rintro ⟨@⟨ι, _, Y, φ, rfl⟩⟩
        have d := IsDefinableSubspace.const (R := R) (c := c) φ.C
        obtain ⟨t, ht⟩ := some d φ.g
        obtain ⟨t', ht'⟩ := some (d.ker φ.g) φ.p
        refine ⟨_, ⟨_, inferInstance, φ.C, rfl⟩, t + t', fun z s b => ?_⟩
        have b := ht z s b
        rw [add_comm (d.ker _).cls, add_assoc] at b
        have b := ht' z _ (mono _ _ _ b)
        rw [add_assoc, add_assoc] at b; exact mono _ _ _ b)
  refine ⟨H, pos, fun ι _ C => zero _ ⟨_, _, C, rfl⟩, fun ι κ _ _ Y d f D E hf => ?_⟩
  have := rule _ _ _ (exact d f hf)
  rw [map_add] at this; linarith

end Lengths
end GaussianFoundations.Cube
