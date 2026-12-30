-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Limit.Basic
import GaussianModel.Foundations.Limit.Divisors
import GaussianModel.Foundations.Ultralimits.Completeness
import GaussianModel.Foundations.Classes.DirectSums

noncomputable section
namespace GaussianFoundations
open Filter Topology Lin.Sub
variable {I ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {L : I → Lin} [∀ n, Ranked (L n)] {c : I → ℝ}
  {K : Lin} [Ranked K] {P : Families L}

namespace UltraOn
variable (Λ : UltraOn 𝒰 P K) {J : Type} {l : Filter J} {u : J → I} {Z Z' : ∀ j, (L (u j)).Sub ι} {X : ∀ n, (L n).Sub ι} {Y Y' : K.Sub ι}

/-- Predicate for optimal degree used in `UltraOn.rep_lim`, `UltraOn.Rep.inf`. -/
def Rep (l : Filter J) (u : J → I) (Z : ∀ j, (L (u j)).Sub ι) (Y : K.Sub ι) : Prop :=
  ∃ X, P X ∧ Λ.lim X = Y ∧ Tendsto (fun j => dist (Z j) (X (u j))) l (𝓝 0)

theorem rep_lim (h : P X) : Λ.Rep l u (fun j => X (u j)) (Λ.lim X) := ⟨X, h, rfl, by simpa using tendsto_const_nhds⟩

variable {Λ}

theorem Rep.congr (h : Λ.Rep l u Z Y) (e : Tendsto (fun j => dist (Z' j) (Z j)) l (𝓝 0)) : Λ.Rep l u Z' Y :=
  h.imp fun _ h => ⟨h.1, h.2.1, squeeze_zero (by simp) (fun j => dist_triangle _ (Z j) _) (by simpa using e.add h.2.2)⟩

theorem Rep.inf : Λ.Rep l u Z Y → Λ.Rep l u Z' Y' → Λ.Rep l u (fun j => Z j ⊓ Z' j) (Y ⊓ Y') := by
  rintro ⟨X, p, rfl, t⟩ ⟨X', p', rfl, t'⟩
  exact ⟨_, P.inf p p', Λ.lim_inf p p', squeeze_zero (by simp) (fun _ => dist_inf_inf ..) (by simpa using t.add t')⟩

theorem Rep.map (f : Mat ι κ) : Λ.Rep l u Z Y → Λ.Rep l u (fun j => (Z j).map f) (Y.map f) := by
  rintro ⟨X, p, rfl, t⟩; exact ⟨_, P.map p, Λ.lim_map f p, squeeze_zero (by simp) (fun _ => dist_map_le ..) t⟩

theorem Rep.comap (f : Mat κ ι) : Λ.Rep l u Z Y → Λ.Rep l u (fun j => (Z j).comap f) (Y.comap f) := by
  rintro ⟨X, p, rfl, t⟩; exact ⟨_, P.comap p, Λ.lim_comap f p, squeeze_zero (by simp) (fun _ => dist_comap_le ..) t⟩

theorem Rep.top : Λ.Rep (ι := ι) l u (fun _ => ⊤) ⊤ := by simpa using Λ.rep_lim (l := l) (u := u) (ι := ι) P.top
theorem Rep.bot : Λ.Rep (ι := ι) l u (fun _ => ⊥) ⊥ := by simpa using Λ.rep_lim (l := l) (u := u) (ι := ι) P.bot

theorem Rep.tendsto_dist : Λ.Rep l u Z Y → Λ.Rep 𝒰 (fun n => n) X Y' → Tendsto u l 𝒰 →
    Tendsto (fun j => dist (Z j) (X (u j))) l (𝓝 (dist Y Y')) := by
  rintro ⟨A, p, rfl, t⟩ ⟨B, p', rfl, t'⟩ hu
  exact ((Λ.tendsto_dist p p').comp hu).congr_dist <|
    squeeze_zero (by simp) (fun _ => (dist_comm ..).trans_le (dist_dist_dist_le ..)) (by simpa using t.add (t'.comp hu))

variable [∀ n, Degrees (L n)] (Λ) (c) {𝒱 : Ultrafilter (ℝ × I)} {C : ℝ}

variable (𝒱) in
/-- Construction for optimal degree used in `UltraOn.Rep.heights`, `UltraOn.Rep.heights_iff`. -/
def heights (Y : K.Sub ι) : Set ℝ :=
  {C | ∃ Z : ∀ j : ℝ × I, (L j.2).Sub ι, Λ.Rep 𝒱.toFilter Prod.snd Z Y ∧ (∀ j, Bdl (Z j)) ∧ Tendsto (fun j : ℝ × I => ht (Z j) / c j.2) 𝒱 (𝓝 C)}

variable {Λ c} (pos : ∀ n, 0 < c n)
include pos

theorem Rep.heights {Z} {a : ℝ × I → ℝ} (r : Λ.Rep 𝒱.toFilter Prod.snd Z Y) (b : ∀ j, Bdl (Z j)) (t : Tendsto a 𝒱 (𝓝 C))
    (e : ∀ᶠ j in 𝒱, ht (Z j) / c j.2 ≤ a j) : ∃ C' ∈ Λ.heights c 𝒱 Y, C' ≤ C ∧ Tendsto (fun j => ht (Z j) / c j.2) 𝒱 (𝓝 C') := by
  have := Limit.tendsto_of_bounded (𝒰 := 𝒱) (f := fun j => ht (Z j) / c j.2) (C := C + 1) <| by
    filter_upwards [e, t.eventually_le_const (lt_add_one C)] with j e t
    rw [abs_of_nonneg (div_nonneg (ht_nonneg (b j)) (pos _).le)]; exact e.trans t
  exact ⟨_, ⟨Z, r, b, this⟩, le_of_tendsto_of_tendsto this t e, this⟩

theorem Rep.heights_iff (h𝒱 : 𝒱 ≤ (𝓝[>] (0 : ℝ)).curry (𝒰 : Filter I)) (r : Λ.Rep 𝒰 (fun n => n) X Y) :
    (∃ C' ∈ Λ.heights c 𝒱 Y, C' ≤ C) ↔ ∀ ε > 0, ∀ᶠ n in 𝒰, ∃ Z, Bdl Z ∧ dist Z (X n) ≤ ε ∧ ht Z / c n ≤ C + ε := by
  have snd : Tendsto Prod.snd 𝒱.toFilter (𝒰 : Filter I) := tendsto_snd.mono_left (h𝒱.trans curry_le_prod)
  have fst : Tendsto Prod.fst 𝒱.toFilter (𝓝 (0 : ℝ)) := (tendsto_fst.mono_left (h𝒱.trans curry_le_prod)).mono_right nhdsWithin_le_nhds
  refine ⟨fun ⟨C', ⟨Z, z, b, t⟩, l⟩ ε e => Ultrafilter.frequently_iff_eventually.1 (snd.frequently (Eventually.frequently ?_)), fun h => ?_⟩
  · filter_upwards [t.eventually_le_const (lt_add_of_le_of_pos l e), (z.tendsto_dist r snd).eventually_le_const (u := ε) (by simpa)] with j t d
    exact ⟨_, b j, d, t⟩
  have key (j : ℝ × I) : ∃ Z : (L j.2).Sub ι, Bdl Z ∧ ((∃ Z, Bdl Z ∧ dist Z (X j.2) ≤ j.1 ∧ ht Z / c j.2 ≤ C + j.1) →
      dist Z (X j.2) ≤ j.1 ∧ ht Z / c j.2 ≤ C + j.1) := by
    by_cases e : ∃ Z, Bdl Z ∧ dist Z (X j.2) ≤ j.1 ∧ ht Z / c j.2 ≤ C + j.1
    exacts [e.imp fun _ e => ⟨e.1, fun _ => e.2⟩, ⟨_, Bdl.top, (e.elim ·)⟩]
  choose Z b k using key
  have e := Eventually.mono (f := 𝒱) (h𝒱 (by exact eventually_curry_iff.2 (eventually_nhdsWithin_of_forall h))) k
  obtain ⟨C', m, l, -⟩ := Rep.heights pos (Y := Y) (Λ := Λ) (.congr (Z := fun j : ℝ × I => X j.2) (r.imp fun _ r => ⟨r.1, r.2.1, r.2.2.comp snd⟩)
    (squeeze_zero' (by simp) (e.mono fun _ => And.left) fst)) b (fst.const_add C) (e.mono fun _ => And.right)
  exact ⟨C', m, by simpa using l⟩

variable (Λ) in
theorem exists_limit (dense : ∀ {ι : Type} [Finite ι] {X : ∀ n, (L n).Sub ι}, P X → ∀ ε > 0,
      ∃ Z C, P Z ∧ ∀ᶠ n in 𝒰, Bdl (Z n) ∧ dist (Z n) (X n) ≤ ε ∧ ht (Z n) / c n ≤ C) :
    ∃ (_ : Degrees K) (Γ : Limit 𝒰 L c K), ∀ {ι : Type} [Finite ι] {X : ∀ n, (L n).Sub ι}, P X → Γ.To X (Λ.lim X) := by
  obtain ⟨𝒟, t, tsup, tinf, ext, ex, td⟩ := Limit.exists_divisors 𝒰 L pos
  have mono n {D E} (h : D ≤ E) : t n D ≤ t n E := by rw [← sup_eq_right, ← tsup, sup_eq_right.2 h]
  have : ((𝓝[>] (0 : ℝ)).curry (𝒰 : Filter I)).NeBot := (frequently_true_iff_neBot _).1 ((frequently_curry_iff _).2 (.of_forall fun _ => .of_forall fun _ => trivial))
  obtain ⟨𝒱, h𝒱⟩ := exists_ultrafilter_le ((𝓝[>] (0 : ℝ)).curry (𝒰 : Filter I))
  have snd : Tendsto Prod.snd 𝒱.toFilter (𝒰 : Filter I) := tendsto_snd.mono_left (h𝒱.trans curry_le_prod)
  have rep {ι : Type} [Finite ι] (Y : K.Sub ι) : ∃ X, Λ.Rep 𝒰 (fun n => n) X Y := by
    obtain ⟨X, p, rfl⟩ := Λ.surjective Y; exact ⟨X, Λ.rep_lim p⟩
  have hv {ι : Type} [Finite ι] (D : ι → 𝒟.group) (Y : K.Sub ι) : ∃ v, ∀ {J} {l : Filter J} {u Z}, Tendsto u l 𝒰 → Λ.Rep l u Z Y →
      Tendsto (fun j => vol (fun i => t (u j) (D i)) (Z j) / c (u j)) l (𝓝 v) := by
    obtain ⟨V, hV⟩ := Finite.exists_le fun i => D i ⊔ -D i
    have lip n (A B : (L n).Sub ι) : |vol (fun i => t n (D i)) A / c n - vol (fun i => t n (D i)) B / c n| ≤ ddeg (t n V) / c n * dist A B := by
      rw [← sub_div, abs_div, abs_of_pos (pos n), div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (abs_vol_sub_le (fun i => by simpa only [tsup, map_neg, abs] using mono n (hV i)) ..) (pos n).le
    obtain ⟨X, r⟩ := rep Y
    have := Limit.tendsto_of_bounded <| (((td V).mul (r.tendsto_dist .bot tendsto_id)).eventually_le_const (lt_add_one _)).mono fun n => (lip ..).trans
    simp only [vol_bot, zero_div, sub_zero] at this
    exact ⟨_, fun hu z => (this.comp hu).congr_dist <| squeeze_zero (by simp) (fun j => (dist_comm ..).trans_le (lip ..))
      (by simpa using ((td V).comp hu).mul (z.tendsto_dist r hu))⟩
  choose v hv using @hv
  have low {ι : Type} [Finite ι] {Y : K.Sub ι} {C} : C ∈ Λ.heights c 𝒱 Y → 0 ≤ C :=
    fun ⟨_, _, b, t⟩ => ge_of_tendsto' t fun j => div_nonneg (ht_nonneg (b j)) (pos _).le
  have le {ι : Type} [Finite ι] {Y : K.Sub ι} {C} (h : C ∈ Λ.heights c 𝒱 Y) := csInf_le ⟨0, fun _ => low⟩ h
  have best {ι : Type} [Finite ι] {Y : K.Sub ι} (h : (Λ.heights c 𝒱 Y).Nonempty) : sInf (Λ.heights c 𝒱 Y) ∈ Λ.heights c 𝒱 Y := by
    obtain ⟨X, r⟩ := rep Y
    obtain ⟨C, m, l⟩ := (r.heights_iff pos h𝒱 (C := sInf (Λ.heights c 𝒱 Y))).2 fun ε e => by
      obtain ⟨C, m, l⟩ := Real.lt_sInf_add_pos h (half_pos e)
      filter_upwards [(r.heights_iff pos h𝒱).1 ⟨C, m, l.le⟩ _ (half_pos e)] with n ⟨Z, b, _, _⟩ using ⟨Z, b, by linarith, by linarith⟩
    rwa [← l.antisymm (le m)]
  have key {ι : Type} [Finite ι] {X} {Y : K.Sub ι} {C} (r : Λ.Rep 𝒰 (fun n => n) X Y) :=
    Iff.trans (a := (Λ.heights c 𝒱 Y).Nonempty ∧ sInf (Λ.heights c 𝒱 Y) ≤ C)
      ⟨fun h => ⟨_, best h.1, h.2⟩, fun ⟨_, m, l⟩ => ⟨⟨_, m⟩, (le m).trans l⟩⟩ (r.heights_iff pos h𝒱 (C := C))
  have dv n {a b : ℝ} (h : a ≤ b) := div_le_div_of_nonneg_right h (pos n).le
  have split {ι κ : Type} [Finite ι] [Finite κ] {Z Z'} {Y : K.Sub ι} {Y' : K.Sub κ} {a : ℝ × I → ℝ} {C} (r : Λ.Rep 𝒱.toFilter Prod.snd Z Y)
      (r' : Λ.Rep 𝒱.toFilter Prod.snd Z' Y') (t : Tendsto (fun j => a j / c j.2) 𝒱 (𝓝 C)) (h : ∀ j, Bdl (Z j) ∧ Bdl (Z' j) ∧ ht (Z j) + ht (Z' j) ≤ a j) :
      sInf (Λ.heights c 𝒱 Y) + sInf (Λ.heights c 𝒱 Y') ≤ C := by
    choose b b' e using h
    obtain ⟨A, m, -, s⟩ := r.heights pos b t (.of_forall fun j => dv _ (by linarith [e j, ht_nonneg (b' j)]))
    obtain ⟨B, m', -, s'⟩ := r'.heights pos b' t (.of_forall fun j => dv _ (by linarith [e j, ht_nonneg (b j)]))
    exact (add_le_add (le m) (le m')).trans (le_of_tendsto_of_tendsto' (s.add s') t fun j => (add_div ..).ge.trans (dv _ (e j)))
  let B : Class K :=
    { Mem Y := (Λ.heights c 𝒱 Y).Nonempty
      top := ⟨0, _, .top, by simp⟩
      inf := fun ⟨_, _, r, b, t⟩ ⟨_, _, r', b', t'⟩ => ((r.inf r').heights pos (fun j => Bdl.inf (b j) (b' j)) (t.add t')
        (.of_forall fun j => (dv _ (ht_inf_le (b j) (b' j))).trans (add_div ..).le)).imp fun _ => And.left
      map := fun ⟨_, _, r, b, t⟩ => ((r.map _).heights pos (fun j => Bdl.map (b j)) t (.of_forall fun j => dv _ (ht_map_le _ (b j)))).imp fun _ => And.left
      comap := fun ⟨_, _, r, b, t⟩ =>
        ((r.comap _).heights pos (fun j => Bdl.comap (b j)) t (.of_forall fun j => dv _ (ht_comap_le _ (b j)))).imp fun _ => And.left }
  have trk {ι : Type} [Finite ι] {X} {Y : K.Sub ι} (r : Λ.Rep 𝒰 (fun n => n) X Y) : Tendsto (fun n => rk (X n)) 𝒰 (𝓝 (rk Y)) := by
    simpa [dist_eq_rk] using r.tendsto_dist .bot tendsto_id
  have hv' {ι : Type} [Finite ι] D {X} {Y : K.Sub ι} (r : Λ.Rep 𝒰 (fun n => n) X Y) := hv D Y (u := fun n => n) tendsto_id r
  let deg : Degrees K :=
    { divisors := 𝒟, Bdl := B, ht Y := sInf (Λ.heights c 𝒱 Y), vol := v
      dense := Metric.dense_iff.2 fun Y ε e => by
        obtain ⟨X, p, rfl⟩ := Λ.surjective Y
        obtain ⟨Z, C, q, h⟩ := dense p _ (half_pos e)
        exact ⟨_, (le_of_tendsto (Λ.tendsto_dist q p) (h.mono fun _ h => h.2.1)).trans_lt (half_lt_self e),
          ((key (C := C) (Λ.rep_lim q)).2 fun ε e => h.mono fun n h => ⟨_, h.1, by simpa using e.le, by linarith [h.2.2]⟩).1⟩
      closed C := isClosed_of_closure_subset fun Y h => (rep Y).elim fun X r => (key r).2 fun ε e => by
        obtain ⟨Y', m, d⟩ := Metric.mem_closure_iff.1 h _ (half_pos e)
        obtain ⟨X', r'⟩ := rep Y'
        filter_upwards [(key r').1 m _ (half_pos e), (r.tendsto_dist r' tendsto_id).eventually_le_const d] with n ⟨Z, b, _, _⟩ _
        exact ⟨Z, b, by linarith [dist_triangle_right Z (X n) (X' n)], by linarith⟩
      ht_nonneg h := low (best h)
      ht_top := (le ⟨_, .top, by simp⟩).antisymm (low (best B.top))
      ht_prod {ι κ _ _ X Y} h h' := le_antisymm (by
        obtain ⟨Z, r, b, t⟩ := best h; obtain ⟨Z', r', b', t'⟩ := best h'
        exact le ⟨fun j => (Z j).prod (Z' j), (r.comap _).inf (r'.comap _), fun j => Bdl.prod (b j) (b' j),
          by simpa only [ht_prod (b _) (b' _), add_div] using t.add t'⟩) (by
        obtain ⟨Z, r, b, t⟩ := best (B.prod h h')
        have := split (r.map .fst) ((r.inf (Rep.bot.comap .fst)).map .snd) t fun j => by
          have k := Bdl.inf (b j) (Bdl.comap (f := .fst) Bdl.bot)
          exact ⟨Bdl.map (b j), Bdl.map k, by linarith [ht_exact .fst (b j), ht_map_le .snd k]⟩
        simpa [comap_fst, ← Lin.Sub.prod_inf] using this)
      continuous_vol {ι _} D := by
        obtain ⟨V, hV⟩ := Finite.exists_le fun i => D i ⊔ -D i
        refine (LipschitzWith.of_le_add_mul' (𝒟.degree V) fun Y Y' => ?_).continuous
        obtain ⟨X, r⟩ := rep Y; obtain ⟨X', r'⟩ := rep Y'
        refine le_of_tendsto_of_tendsto' (hv' D r) ((hv' D r').add ((td V).mul (r.tendsto_dist r' tendsto_id))) fun n => ?_
        linear_combination dv n <| le_of_abs_le <|
          abs_vol_sub_le (D := fun i => t n (D i)) (fun i => by simpa only [tsup, map_neg, abs] using mono n (hV i)) (X n) (X' n)
      vol_bot D := tendsto_nhds_unique (hv' D .bot) (by simp [vol_bot])
      vol_zero Y := (rep Y).elim fun X r => tendsto_nhds_unique (hv' _ r) (by simp)
      vol_add D E Y := (rep Y).elim fun X r => tendsto_nhds_unique (hv' _ r) <| by
        simpa only [map_add, vol_add_const, add_div, mul_div_assoc] using (hv' D r).add ((trk r).mul (td E))
      vol_prod D E Y Y' := by
        obtain ⟨X, r⟩ := rep Y; obtain ⟨X', r'⟩ := rep Y'
        refine tendsto_nhds_unique (hv' _ ((r.comap _).inf (r'.comap _))) (((hv' D r).add (hv' E r')).congr fun n => ?_)
        rw [← add_div, ← vol_prod]; congr 2; ext1 (_ | _) <;> rfl
      vol_diagonal D E := tendsto_nhds_unique (hv' _ (Rep.bot.comap _)) <| (td _).congr fun n => by
        rw [tinf]; refine congrArg (· / c n) ((Degrees.vol_diagonal ..).symm.trans ?_); congr 1; ext1 (_ | _) <;> rfl
      exact {ι κ _ _ f D E X} i h := by
        obtain ⟨Z, r, b, s⟩ := best h
        have k j := Bdl.inf (b j) (Bdl.comap (f := f) Bdl.bot)
        have r₁ := r.inf (Rep.bot.comap f)
        obtain ⟨A, m, -, s₁⟩ := r₁.heights pos k s (.of_forall fun j => dv _ (ht_inf_neutral (b j) (by in_class)))
        obtain ⟨B, m', -, s₂⟩ := (r.map f).heights pos (fun j => Bdl.map (b j)) s (.of_forall fun j => dv _ (ht_map_le _ (b j)))
        have := le_of_tendsto_of_tendsto' ((hv D _ snd r).sub s) (((hv D _ snd r₁).sub s₁).add ((hv E _ snd (r.map f)).sub s₂)) fun j => by
          linear_combination dv j.2 (Degrees.exact (f := f) (D := fun i => t j.2 (D i)) (E := fun i => t j.2 (E i))
            (fun k x h => i k x fun i l => h i (mono _ l)) (b j))
        linarith [le m, le m'] }
  exact ⟨deg, ⟨pos, Λ.Rep 𝒰 fun n => n, .top, .inf, (.map ·), (.comap ·), .congr, rep, trk, key, t, tsup, ext _ _, ex, td, hv'⟩, Λ.rep_lim⟩

end UltraOn

variable [∀ n, Degrees (L n)] (pos : ∀ n, 0 < c n)

variable (𝒰 L) in
/-- Construction for optimal degree used in `closed_tameFamilies`. -/
def tameFamilies : Families L where
  Mem := Tame 𝒰 c
  top := .of_ht_le (C := 0) (by simp)
  inf h h' ε e := by
    obtain ⟨A, h⟩ := h _ (half_pos e); obtain ⟨B, h'⟩ := h' _ (half_pos e)
    refine ⟨A + B, ?_⟩
    filter_upwards [h, h'] with n ⟨Z, b, _, h⟩ ⟨Z', b', _, h'⟩
    exact ⟨_, Bdl.inf b b', (dist_inf_inf ..).trans (by linarith), by
      linear_combination div_le_div_of_nonneg_right (ht_inf_le b b') (pos n).le + h + h'⟩
  map h ε e := (h ε e).imp fun _ h => h.mono fun n ⟨_, b, d, h⟩ =>
    ⟨_, Bdl.map b, (dist_map_le ..).trans d, (div_le_div_of_nonneg_right (ht_map_le _ b) (pos n).le).trans h⟩
  comap h ε e := (h ε e).imp fun _ h => h.mono fun n ⟨_, b, d, h⟩ =>
    ⟨_, Bdl.comap b, (dist_comap_le ..).trans d, (div_le_div_of_nonneg_right (ht_comap_le _ b) (pos n).le).trans h⟩

theorem closed_tameFamilies : (tameFamilies 𝒰 L pos).Closed 𝒰 :=
  Families.closed_of_approx fun _ h => Tame.of_near (by simpa only [dist_comm, tameFamilies] using h)

variable (𝒰 L) in
include pos in
protected theorem Limit.exists : ∃ (K : Lin) (_ : Ranked K) (_ : Degrees K) (Λ : Limit 𝒰 L c K),
    (∀ {ι : Type} [Finite ι] {X : ∀ n, (L n).Sub ι}, Tame 𝒰 c X → ∃ Y, Λ.To X Y) ∧ (Unbounded (𝒰 : Filter I) → Complete K) := by
  obtain ⟨K, _, ⟨Λ⟩⟩ := UltraOn.exists 𝒰 (tameFamilies 𝒰 L pos)
  obtain ⟨_, Γ, h⟩ := Λ.exists_limit pos fun {ι _ X} h ε e => by
    obtain ⟨C, h⟩ := h ε e
    obtain ⟨Z, h⟩ := Filter.skolem.1 h
    exact ⟨Z, C, Tame.of_ht_le (h.mono fun _ h => ⟨h.1, h.2.2⟩), h⟩
  exact ⟨K, _, _, Γ, fun t => ⟨_, h t⟩, fun _ => Λ.complete (closed_tameFamilies pos)⟩

end GaussianFoundations
