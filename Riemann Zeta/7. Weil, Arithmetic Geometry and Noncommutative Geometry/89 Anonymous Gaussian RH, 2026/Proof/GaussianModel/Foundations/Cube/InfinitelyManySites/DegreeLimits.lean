-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Defs.TensorSubobjectAxioms
import GaussianModel.Foundations.Ultralimits.Completeness

noncomputable section
namespace GaussianFoundations.Cube
open Lin.Sub Filter Topology
variable {ι κ : Type} [Finite ι] [Finite κ]

theorem inf_eq_ker {L : Lin} (X Y : L.Sub ι) : X ⊓ Y = (X.prod Y ⊓ ker (.fst - .snd)).map .fst := by
  ext x; refine ⟨fun h => ⟨Sum.elim x x, by simpa using h, by simp⟩, ?_⟩
  rintro ⟨y, h, rfl⟩; simp [sub_eq_zero] at h ⊢; grind

theorem comap_eq_ker {L : Lin} (f : Mat ι κ) (X : L.Sub κ) :
    X.comap f = ((⊤ : L.Sub ι).prod X ⊓ ker (f.comp .fst - .snd)).map .fst := by
  ext x; refine ⟨fun h => ⟨Sum.elim x (f.app x), by simpa using h, by simp⟩, ?_⟩
  rintro ⟨y, h, rfl⟩; simp [sub_eq_zero] at h ⊢; grind

/-- Structure for degree limits with fields including `degree`, `Def`, `ht`, `vol`. See `Cube.PreDegrees.ht_le`. -/
structure PreDegrees (𝒟 : Divisors) (L : Lin) [Ranked L] where
  /-- Field of `PreDegrees` used by `Cube.InfiniteSiteLimit.HtLe.map`, `Cube.InfiniteSiteLimit.HtLe.ker`. -/
  degree : 𝒟.group → ℝ
  /-- Field of `PreDegrees` used by `Cube.PreDegrees.ht_le`, `Cube.InfiniteSiteLimit.Tame.of_le`. -/
  Def : Class L
  /-- Field of `PreDegrees` used by `Cube.PreDegrees.ht_le`, `Cube.InfiniteSiteLimit.Tame.of_le`. -/
  ht {ι : Type} [Finite ι] : L.Sub ι → ℝ
  /-- Field of `PreDegrees` used by `Cube.InfiniteSiteLimit.tendsto_volume`, `Cube.InfiniteSiteLimit.exists_lipschitz`. -/
  vol {ι : Type} [Finite ι] (D : ι → 𝒟.group) (X : L.Sub ι) : ℝ
  ht_nonneg {ι : Type} [Finite ι] {X : L.Sub ι} : Def X → 0 ≤ ht X
  ht_top {ι : Type} [Finite ι] : ht (⊤ : L.Sub ι) = 0
  ht_prod {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} {Y : L.Sub κ} : Def X → Def Y → ht (X.prod Y) = ht X + ht Y
  lipschitz {ι : Type} [Finite ι] {D E} {X Y : L.Sub ι} : (∀ i, D i ≤ E ∧ -D i ≤ E) → 0 ≤ E → Def X → Def Y →
    dist (vol D X) (vol D Y) ≤ degree E * dist X Y
  vol_bot {ι : Type} [Finite ι] (D) : vol D (⊥ : L.Sub ι) = 0
  vol_zero {ι : Type} [Finite ι] (X : L.Sub ι) : vol (fun _ => 0) X = 0
  vol_add {ι : Type} [Finite ι] (D E) {X : L.Sub ι} : Def X → vol (fun i => D i + E) X = vol D X + rk X * degree E
  vol_prod {ι κ : Type} [Finite ι] [Finite κ] (D E) {X : L.Sub ι} {Y : L.Sub κ} : Def X → Def Y →
    vol (Sum.elim D E) (X.prod Y) = vol D X + vol E Y
  vol_diagonal (D E : 𝒟.group) :
    vol (Sum.elim (fun _ => D) fun _ => E) (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) = degree (D ⊓ E)
  exact {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {D E} {X : L.Sub ι} : f.Integral D E → Def X →
    vol D X - ht X ≤ (vol D (X ⊓ ker f) - ht (X ⊓ ker f)) + (vol E (X.map f) - ht (X.map f))

variable {𝒟 : Divisors}

omit [Finite ι] [Finite κ] in
theorem integral_zero (f : Mat ι κ) : f.Integral (fun _ => (0 : 𝒟.group)) fun _ => 0 := fun k x h => by
  simp [show x = 0 from funext fun i => h i le_rfl]

theorem PreDegrees.ht_le {L : Lin} [Ranked L] (p : PreDegrees 𝒟 L) {X : L.Sub ι} (d : p.Def X) (f : Mat ι κ) :
    p.ht (X ⊓ ker f) ≤ p.ht X ∧ p.ht (X.map f) ≤ p.ht X := by
  have := p.exact (integral_zero f) d
  simp only [p.vol_zero] at this
  constructor <;> linarith [p.ht_nonneg (X := X ⊓ ker f) (by in_class), p.ht_nonneg (X := X.map f) (by in_class)]

namespace InfiniteSiteLimit
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Ranked (L i)] {p : ∀ i, PreDegrees 𝒟 (L i)}
  {X : ∀ i, (L i).Sub ι}

variable (𝒰 p) in
/-- Predicate for degree limits used in `Cube.InfiniteSiteLimit.Tame.top`, `Cube.InfiniteSiteLimit.Tame.map`. -/
def Tame (X : ∀ i, (L i).Sub ι) : Prop := (∀ i, (p i).Def (X i)) ∧ ∀ ε > 0, ∃ (Z : ∀ i, (L i).Sub ι) (C : ℝ),
  (∀ i, (p i).Def (Z i)) ∧ ∀ᶠ i in 𝒰, dist (X i) (Z i) ≤ ε ∧ (p i).ht (Z i) ≤ C

theorem Tame.of_le {C : ℝ} (d : ∀ i, (p i).Def (X i)) (h : ∀ᶠ i in 𝒰, (p i).ht (X i) ≤ C) : Tame 𝒰 p X :=
  ⟨d, fun ε e => ⟨X, C, d, by simpa [e.le]⟩⟩

theorem Tame.top : Tame 𝒰 p fun _ => (⊤ : Lin.Sub _ ι) := .of_le (C := 0) (by simp) (by simp [PreDegrees.ht_top])

theorem Tame.map (h : Tame 𝒰 p X) (f : Mat ι κ) : Tame 𝒰 p fun i => (X i).map f :=
  ⟨fun i => Class.map _ (h.1 i), fun ε e => let ⟨Z, C, d, h⟩ := h.2 ε e; ⟨fun i => (Z i).map f, C,
    fun i => Class.map _ (d i), h.mono fun i h => ⟨(dist_map_le ..).trans h.1, ((p i).ht_le (d i) f).2.trans h.2⟩⟩⟩

theorem Tame.ker (h : Tame 𝒰 p X) (f : Mat ι κ) : Tame 𝒰 p fun i => X i ⊓ ker f :=
  ⟨fun i => by have := h.1 i; in_class, fun ε e => let ⟨Z, C, d, h⟩ := h.2 ε e; ⟨fun i => Z i ⊓ .ker f, C,
    fun i => by have := d i; in_class,
    h.mono fun i h => ⟨(dist_inf_inf ..).trans (by simpa using h.1), ((p i).ht_le (d i) f).1.trans h.2⟩⟩⟩

theorem Tame.prod {Y : ∀ i, (L i).Sub κ} (h : Tame 𝒰 p X) (h' : Tame 𝒰 p Y) : Tame 𝒰 p fun i => (X i).prod (Y i) := by
  refine ⟨fun i => Class.prod _ (h.1 i) (h'.1 i), fun ε e => ?_⟩
  obtain ⟨Z, C, d, h⟩ := h.2 _ (half_pos e)
  obtain ⟨Z', C', d', h'⟩ := h'.2 _ (half_pos e)
  refine ⟨fun i => (Z i).prod (Z' i), C + C', fun i => Class.prod _ (d i) (d' i), ?_⟩
  filter_upwards [h, h'] with i h h'
  exact ⟨(dist_inf_inf ..).trans ((add_le_add (dist_comap_le ..) (dist_comap_le ..)).trans (by linarith)),
    by rw [(p i).ht_prod (d i) (d' i)]; linarith⟩

theorem Tame.comap (h : Tame 𝒰 p X) (f : Mat κ ι) : Tame 𝒰 p fun i => (X i).comap f := by
  have := (((Tame.top (ι := κ)).prod h).ker (f.comp .fst - .snd)).map .fst
  rwa [← funext fun i => comap_eq_ker f (X i)] at this

variable (𝒰 p) in
/-- Construction for degree limits used in `Cube.InfiniteSiteLimit.closed_tame`, `Cube.InfiniteSiteLimit.HtLe.le`. -/
def tame : Families L where
  Mem X := Tame 𝒰 p X
  top := .top
  map h := h.map _
  inf h h' := by simpa only [← inf_eq_ker] using ((h.prod h').ker (.fst - .snd)).map .fst
  comap h := h.comap _

theorem closed_tame : (tame 𝒰 p).Closed 𝒰 := fun X k h a => ⟨fun i => (h _).1 i, fun ε e => by
  obtain ⟨n, hn⟩ := a _ (half_pos e)
  obtain ⟨Z, C, d, h⟩ := (h n).2 _ (half_pos e)
  exact ⟨Z, C, d, (hn.and h).mono fun i h => ⟨by linarith [dist_triangle (X (k i) i) (X n i) (Z i)], h.2.2⟩⟩⟩

variable {K : Lin} [Ranked K] (Λ : UltraOn 𝒰 (tame 𝒰 p) K)

/-- Construction for degree limits used in `Cube.InfiniteSiteLimit.volume_zero`, `Cube.InfiniteSiteLimit.tendsto_volume`. -/
def volume (D : ι → 𝒟.group) (Y : K.Sub ι) : ℝ := limUnder (𝒰 : Filter I) fun i => (p i).vol D ((Λ.surjective Y).choose i)

/-- Construction for degree limits used in `Cube.InfiniteSiteLimit.HtLe`. -/
def reps : Set (K.Sub ι × ℝ) := {y | ∃ X, tame 𝒰 p X ∧ Λ.lim X = y.1 ∧ ∀ᶠ i in 𝒰, (p i).ht (X i) ≤ y.2}

/-- `(Y, c) ∈ closure (reps Λ)`, as used in `Cube.InfiniteSiteLimit.HtLe.le`, `Cube.InfiniteSiteLimit.HtLe.top`. -/
def HtLe (Y : K.Sub ι) (c : ℝ) : Prop := (Y, c) ∈ closure (reps Λ)

variable {Λ} {Y : K.Sub ι} {c : ℝ}

theorem HtLe.of_tendsto (t : tame 𝒰 p X) {b : I → ℝ} (l : ∀ᶠ i in 𝒰, (p i).ht (X i) ≤ b i) (h : Tendsto b 𝒰 (𝓝 c)) :
    HtLe Λ (Λ.lim X) c :=
  map_mem_closure (f := fun c => (Λ.lim X, c)) (s := Set.Ioi c) (t := reps Λ) (by fun_prop) (by simp) fun d hd =>
    ⟨X, t, rfl, (l.and (h.eventually_le_const hd)).mono fun _ h => h.1.trans h.2⟩

theorem HtLe.nonneg (h : HtLe Λ Y c) : 0 ≤ c :=
  closure_minimal (s := reps Λ) (t := {y : K.Sub ι × ℝ | 0 ≤ y.2})
    (fun _ ⟨_, t, _, h⟩ => let ⟨i, h⟩ := h.exists; ((p i).ht_nonneg (t.1 i)).trans h)
    (isClosed_le continuous_const continuous_snd) h

theorem HtLe.top : HtLe Λ (⊤ : K.Sub ι) 0 := subset_closure ⟨_, Tame.top, Λ.lim_top, by simp [PreDegrees.ht_top]⟩

theorem HtLe.mono {d : ℝ} (h : HtLe Λ Y c) (l : c ≤ d) : HtLe Λ Y d := by
  simpa [HtLe] using map_mem_closure (f := fun y : K.Sub ι × ℝ => (y.1, y.2 + (d - c))) (t := reps Λ) (by fun_prop) h
    fun y ⟨X, t, e, h⟩ => ⟨X, t, e, h.mono fun i h => by dsimp; linarith⟩

theorem HtLe.prod {Z : K.Sub κ} {d : ℝ} (h : HtLe Λ Y c) (h' : HtLe Λ Z d) : HtLe Λ (Y.prod Z) (c + d) := by
  refine map_mem_closure₂ (f := fun (y : K.Sub ι × ℝ) (z : K.Sub κ × ℝ) => (y.1.prod z.1, y.2 + z.2))
    (x := (Y, c)) (y := (Z, d)) (s := reps Λ) (t := reps Λ) (u := reps Λ) ?_ h h' ?_
  · exact (((continuous_comap _).comp continuous_fst.fst).inf ((continuous_comap _).comp continuous_snd.fst)).prodMk
      (continuous_fst.snd.add continuous_snd.snd)
  rintro ⟨y, c⟩ ⟨X, t, e : _ = y, h⟩ ⟨z, d⟩ ⟨X', t', e' : _ = z, h'⟩
  exact ⟨fun i => (X i).prod (X' i), Tame.prod t t', by rw [Λ.lim_prod t t', e, e'],
    (h.and h').mono fun i h => ((p i).ht_prod (t.1 i) (t'.1 i)).trans_le (add_le_add h.1 h.2)⟩

theorem HtLe.le (h : HtLe Λ Y c) : sInf {c | HtLe Λ Y c} ≤ c := csInf_le ⟨0, fun _ => HtLe.nonneg⟩ h

theorem HtLe.least (h : ∃ c, HtLe Λ Y c) : HtLe Λ Y (sInf {c | HtLe Λ Y c}) :=
  IsClosed.csInf_mem (s := {c | HtLe Λ Y c}) (isClosed_closure.preimage (Continuous.prodMk_right Y)) h ⟨0, fun _ => HtLe.nonneg⟩

variable (hp : ∀ D, ∀ᶠ i in 𝒰, (p i).degree D = 𝒟.degree D)
include hp

theorem exists_lipschitz (D : ι → 𝒟.group) : ∃ C, ∀ᶠ i in 𝒰, ∀ X Y, (p i).Def X → (p i).Def Y →
    dist ((p i).vol D X) ((p i).vol D Y) ≤ C * dist X Y := by
  obtain ⟨E, hE⟩ := Finite.exists_le fun i => D i ⊔ -D i
  exact ⟨_, (hp (E ⊔ 0)).mono fun i e _ _ =>
    e ▸ (p i).lipschitz (fun i => sup_le_iff.1 ((hE i).trans le_sup_left)) le_sup_right⟩

variable (Λ) in
theorem tendsto_volume (D : ι → 𝒟.group) (t : tame 𝒰 p X) :
    Tendsto (fun i => (p i).vol D (X i)) 𝒰 (𝓝 (volume Λ D (Λ.lim X))) := by
  obtain ⟨C, hC⟩ := exists_lipschitz hp D
  obtain ⟨t', e⟩ := (Λ.surjective (Λ.lim X)).choose_spec
  unfold volume; generalize (Λ.surjective (Λ.lim X)).choose = Z at *
  refine (tendsto_nhds_limUnder ?_).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hC.mono fun i h => h _ _ (t'.1 i) (t.1 i)) (by simpa using ((Λ.lim_eq_iff t' t).1 e).const_mul C))
  obtain ⟨B, hB⟩ := ((Λ.tendsto_dist t' (Families.bot _)).const_mul C).isBoundedUnder_le
  refine ((isCompact_closedBall (0 : ℝ) B).ultrafilter_le_nhds' (𝒰.map fun i => (p i).vol D (Z i)) ?_).imp fun _ h => h.2
  exact (hC.and hB).mono fun i h => by simpa [PreDegrees.vol_bot] using (h.1 _ ⊥ (t'.1 i) (by simp)).trans h.2

variable (Λ) in
theorem continuous_volume (D : ι → 𝒟.group) : Continuous (volume Λ D) := by
  obtain ⟨C, hC⟩ := exists_lipschitz hp D
  refine (LipschitzWith.of_dist_le' (K := C) fun Y Y' => ?_).continuous
  obtain ⟨X, t, rfl⟩ := Λ.surjective Y; obtain ⟨X', t', rfl⟩ := Λ.surjective Y'
  exact le_of_tendsto_of_tendsto ((tendsto_volume Λ hp D t).dist (tendsto_volume Λ hp D t'))
    ((Λ.tendsto_dist t t').const_mul C) (hC.mono fun i h => h _ _ (t.1 i) (t'.1 i))

theorem volume_zero (Y : K.Sub ι) : volume Λ (fun _ => 0) Y = 0 := by
  obtain ⟨X, t, rfl⟩ := Λ.surjective Y
  simpa [PreDegrees.vol_zero, eq_comm] using tendsto_volume Λ hp (fun _ => 0) t

theorem HtLe.exact (h : HtLe Λ Y c) {f : Mat ι κ} {D E} (hf : f.Integral D E) : ∃ a, HtLe Λ (Y ⊓ ker f) a ∧
    HtLe Λ (Y.map f) (c + volume Λ D (Y ⊓ ker f) + volume Λ E (Y.map f) - volume Λ D Y - a) := by
  let T (y : K.Sub ι × ℝ) := y.2 + volume Λ D (y.1 ⊓ ker f) + volume Λ E (y.1.map f) - volume Λ D y.1
  have cT : Continuous T := by have := continuous_volume Λ hp D; have := continuous_volume Λ hp E; fun_prop
  have key : ∀ y ∈ reps Λ, ∃ a, HtLe Λ (y.1 ⊓ ker f) a ∧ HtLe Λ (y.1.map f) (T y - a) := by
    rintro ⟨_, c⟩ ⟨X, t, rfl, h⟩
    have tk : tame 𝒰 p fun i => X i ⊓ ker f := Tame.ker t f
    have tm : tame 𝒰 p fun i => (X i).map f := Tame.map t f
    have e : Λ.lim X ⊓ ker f = Λ.lim fun i => X i ⊓ ker f := by
      rw [Λ.lim_inf t (by in_families), Λ.lim_comap _ (Families.bot _), Λ.lim_bot]
    obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := 0) (b := c)).ultrafilter_le_nhds' (𝒰.map fun i => (p i).ht (X i ⊓ ker f))
      (h.mono fun i h => ⟨(p i).ht_nonneg (tk.1 i), ((p i).ht_le (t.1 i) f).1.trans h⟩)
    simp only [T, e, ← Λ.lim_map f t]
    exact ⟨a, .of_tendsto tk (.of_forall fun _ => le_rfl) ha, .of_tendsto tm
      (h.mono fun i h => by linarith [(p i).exact hf (t.1 i)])
      (((((tendsto_volume Λ hp D tk).const_add c).add (tendsto_volume Λ hp E tm)).sub (tendsto_volume Λ hp D t)).sub ha)⟩
  obtain ⟨y, hy, t⟩ := mem_closure_iff_seq_limit.1 h
  choose a ha hb using fun n => key _ (hy n)
  obtain ⟨B, hB⟩ := ((cT.tendsto _).comp t).bddAbove_range
  obtain ⟨b, -, φ, hφ, tb⟩ := (isCompact_Icc (a := 0) (b := B)).tendsto_subseq (x := a)
    fun n => ⟨(ha n).nonneg, (sub_nonneg.1 (hb n).nonneg).trans (hB ⟨n, rfl⟩)⟩
  have t := (t.comp hφ.tendsto_atTop).prodMk_nhds tb
  exact ⟨b, IsClosed.mem_of_tendsto (s := {z : (K.Sub ι × ℝ) × ℝ | HtLe Λ (z.1.1 ⊓ ker f) z.2 ∧ HtLe Λ (z.1.1.map f) (T z.1 - z.2)})
    (.and (isClosed_closure.preimage (by fun_prop)) (isClosed_closure.preimage (by fun_prop))) t
    (.of_forall fun n => ⟨ha _, hb _⟩)⟩

theorem HtLe.split (h : HtLe Λ Y c) (f : Mat ι κ) : ∃ a, HtLe Λ (Y ⊓ ker f) a ∧ HtLe Λ (Y.map f) (c - a) := by
  simpa [volume_zero hp] using h.exact hp (integral_zero f)

theorem HtLe.map (h : HtLe Λ Y c) (f : Mat ι κ) : HtLe Λ (Y.map f) c :=
  let ⟨_, a, b⟩ := h.split hp f; b.mono (by linarith [a.nonneg])

theorem HtLe.ker (h : HtLe Λ Y c) (f : Mat ι κ) : HtLe Λ (Y ⊓ ker f) c :=
  let ⟨_, a, b⟩ := h.split hp f; a.mono (by linarith [b.nonneg])

variable (Λ) in
/-- Construction for degree limits in terms of `Divisors`, `Lin`. -/
@[reducible] def degrees : Degrees K where
  divisors := 𝒟
  Bdl := ⟨fun Y => ∃ c, HtLe Λ Y c, ⟨_, .top⟩,
    fun ⟨_, h⟩ ⟨_, h'⟩ => by rw [inf_eq_ker]; exact ⟨_, ((h.prod h').ker hp _).map hp _⟩,
    fun ⟨_, h⟩ => ⟨_, h.map hp _⟩,
    fun ⟨_, h⟩ => by rw [comap_eq_ker]; exact ⟨_, ((HtLe.top.prod h).ker hp _).map hp _⟩⟩
  ht Y := sInf {c | HtLe Λ Y c}
  vol := volume Λ
  dense Y := Metric.mem_closure_iff.2 fun ε e => by
    obtain ⟨X, t, rfl⟩ := Λ.surjective Y
    obtain ⟨Z, C, d, h⟩ := t.2 _ (half_pos e)
    rw [eventually_and] at h
    exact ⟨Λ.lim Z, ⟨C, subset_closure ⟨Z, Tame.of_le d h.2, rfl, h.2⟩⟩,
      (le_of_tendsto (Λ.tendsto_dist t (Tame.of_le d h.2)) h.1).trans_lt (half_lt_self e)⟩
  closed {ι} _ c := by
    convert (isClosed_closure (s := reps Λ (ι := ι))).preimage (Continuous.prodMk_left c)
    exact Set.ext fun Y => ⟨fun h => (HtLe.least h.1).mono h.2, fun h => ⟨⟨c, h⟩, HtLe.le h⟩⟩
  ht_nonneg h := (HtLe.least h).nonneg
  ht_top := HtLe.top.le.antisymm (HtLe.least ⟨_, .top⟩).nonneg
  ht_prod {ι κ _ _ Y Z} h h' := by
    have b := (HtLe.least h).prod (HtLe.least h')
    obtain ⟨a, k, m⟩ := (HtLe.least ⟨_, b⟩).split hp .fst
    have k := k.map hp .snd
    rw [show map .fst (Y.prod Z) = Y from Lin.Sub.ext fun x =>
      ⟨by rintro ⟨y, h, rfl⟩; exact h.1, fun h => ⟨Sum.elim x 0, by simpa using h, by simp⟩⟩] at m
    rw [show map .snd (Y.prod Z ⊓ ker .fst) = Z from Lin.Sub.ext fun x =>
      ⟨by rintro ⟨y, h, rfl⟩; exact h.1.2, fun h => ⟨Sum.elim 0 x, by simpa [funext_iff] using h, by simp⟩⟩] at k
    linarith [b.le, k.le, m.le]
  continuous_vol := continuous_volume Λ hp
  vol_zero := volume_zero hp
  vol_bot D := by simpa [PreDegrees.vol_bot, eq_comm] using tendsto_volume Λ hp D (Families.bot _)
  vol_add D E Y := by
    obtain ⟨X, t, rfl⟩ := Λ.surjective Y
    exact tendsto_nhds_unique_of_eventuallyEq (tendsto_volume Λ hp _ t) ((tendsto_volume Λ hp D t).add
      ((Λ.tendsto_rk t).mul_const _)) ((hp E).mono fun i e => e ▸ (p i).vol_add D E (t.1 i))
  vol_prod D E Y Y' := by
    obtain ⟨X, t, rfl⟩ := Λ.surjective Y; obtain ⟨X', t', rfl⟩ := Λ.surjective Y'
    rw [← Λ.lim_prod t t']
    exact tendsto_nhds_unique_of_eventuallyEq (tendsto_volume Λ hp _ (Tame.prod t t')) ((tendsto_volume Λ hp D t).add
      (tendsto_volume Λ hp E t')) (.of_forall fun i => (p i).vol_prod D E (t.1 i) (t'.1 i))
  vol_diagonal D E := by
    rw [Lin.Sub.ker, ← Λ.lim_bot, ← Λ.lim_comap _ (Families.bot _)]
    exact tendsto_nhds_unique_of_eventuallyEq (tendsto_volume Λ hp _ (by in_families)) tendsto_const_nhds
      ((hp _).mono fun i e => ((p i).vol_diagonal D E).trans e)
  exact hf h := by obtain ⟨a, k, m⟩ := (HtLe.least h).exact hp hf; linarith [k.le, m.le]

end InfiniteSiteLimit
end GaussianFoundations.Cube
