-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.OrderRatios
import GaussianModel.Foundations.Sheaves.ExactTensor
import GaussianModel.Foundations.Classes.PartialEmbeddings

noncomputable section
namespace GaussianFoundations.Graphs
open Lin.Sub Sheaf Places MeasureTheory Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] {P : Class L}

/-- Conditions for ratios of orders with fields `bdl`, `isBundleCondition`, `copy`, `packing`. See `Graphs.Twin.inf`. -/
structure IsShift (τ : PartialRankEmbedding P L) : Prop where
  bdl {ι : Type} [Finite ι] {X : L.Sub ι} : P X → Bdl X
  isBundleCondition {ι : Type} [Finite ι] {X : L.Sub ι} : P X → Bdl (τ X)
  copy {ι : Type} [Finite ι] (g) {X : L.Sub ι} : P X → P (perm g X) ∧ τ (perm g X) = perm g (τ X)
  packing (ι : Type) [Finite ι] [Nonempty ι] : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ Neutral Φ ∧ P Φ ∧ τ Φ = Φ

/-- Predicate for ratios of orders used in `Graphs.Twin.top`, `Graphs.Twin.bot`. -/
def Twin (τ : PartialRankEmbedding P L) (F F' : L.Sheaf ι) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (X : L.Sub κ) (f : Mat κ ι), P X ∧ (sheaf X).map f = F ∧ (sheaf (τ X)).map f = F'

variable {τ : PartialRankEmbedding P L} {F F' G G' : L.Sheaf ι}

theorem twin_sheaf {X : L.Sub ι} (h : P X) : Twin τ (sheaf X) (sheaf (τ X)) := ⟨ι, ‹_›, X, 1, h, by simp⟩

namespace Twin

theorem top : Twin τ (⊤ : L.Sheaf ι) ⊤ := by simpa using twin_sheaf (τ := τ) (P.top (ι := ι))
theorem bot : Twin τ (⊥ : L.Sheaf ι) ⊥ := by simpa using twin_sheaf (τ := τ) (P.bot (ι := ι))

theorem map (g : Mat ι κ) : Twin τ F F' → Twin τ (F.map g) (F'.map g) := by
  rintro ⟨_, _, X, f, h, rfl, rfl⟩; exact ⟨_, _, X, g.comp f, h, by simp only [Lin.Sub.map_map, and_self]⟩

variable (s : IsShift τ)
include s

theorem fibre (g : Mat ι κ) {G G'} : Twin τ F F' → Twin τ G G' → Twin τ (F ⊓ G.comap g) (F' ⊓ G'.comap g) := by
  rintro ⟨α, _, X, f, h, rfl, rfl⟩ ⟨β, _, Y, f', h', rfl, rfl⟩
  have e {X : L.Sub α} {Y : L.Sub β} (b : Bdl X) (b' : Bdl Y) :
      (sheaf (X.prod Y ⊓ ker (f'.comp .snd - (g.comp f).comp .fst))).map (f.comp .fst) = (sheaf X).map f ⊓ ((sheaf Y).map f').comap g := by
    rw [sheaf_inf (by in_class) (by in_class), sheaf_prod b b', sheaf_ker]
    ext x; simp only [Lin.Sub.mem_map, mem_inf, mem_prod, Lin.Sub.mem_comap, Lin.Sub.mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero]
    exact ⟨fun ⟨z, h, e⟩ => ⟨⟨_, h.1.1, e⟩, _, h.1.2, e ▸ h.2⟩, fun ⟨⟨y, h, e⟩, z, h', e'⟩ => ⟨Sum.elim y z, by simp [*]⟩⟩
  refine ⟨_, inferInstance, _, _, by in_class, e (s.bdl h) (s.bdl h'), ?_⟩
  rw [← e (s.isBundleCondition h) (s.isBundleCondition h')]; simp (disch := in_class)

theorem inf (h : Twin τ F F') (h' : Twin τ G G') : Twin τ (F ⊓ G) (F' ⊓ G') := by simpa using fibre s 1 h h'
theorem comap (g : Mat κ ι) (h : Twin τ F F') : Twin τ (F.comap g) (F'.comap g) := by simpa using fibre s g top h

theorem sup (h : Twin τ F F') (h' : Twin τ G G') : Twin τ (F ⊔ G) (F' ⊔ G') := by
  simp only [Lin.Sub.sup_eq_map]; exact ((h.comap s _).inf s (h'.comap s _)).map _

theorem move (g) : Twin τ F F' → Twin τ (move g F) (move g F') := by
  rintro ⟨_, _, X, f, h, rfl, rfl⟩; exact ⟨_, _, _, f, (s.copy g h).1, by simp [(s.copy g h).2]⟩

theorem exists_product {G G' : L.Sheaf κ} : Twin τ F F' → Twin τ G G' →
    ∃ g, Sheaf.Apart F (Sheaf.move g G) ∧ Sheaf.Apart F' (Sheaf.move g G') ∧ Twin τ (F ⊠ Sheaf.move g G) (F' ⊠ Sheaf.move g G') := by
  rintro ⟨α, _, X, f, h, rfl, rfl⟩ ⟨β, _, Y, f', h', rfl, rfl⟩
  obtain ⟨S, hS, o, o'⟩ := Site.exists_large ((eventually_on X).and (eventually_on (τ X)))
  obtain ⟨T, hT, p, p'⟩ := Site.exists_large ((eventually_on Y).and (eventually_on (τ Y)))
  obtain ⟨g, d⟩ := Site.exists_disjoint hT hS
  have e {X : L.Sub α} {Y : L.Sub β} (b : Bdl X) (b' : Bdl Y) (o : On S X) (p : On T Y) :
      Sheaf.Apart ((sheaf X).map f) (Sheaf.move g ((sheaf Y).map f')) ∧
      (sheaf (X.tens (perm g Y))).map (f.tens f') = (sheaf X).map f ⊠ Sheaf.move g ((sheaf Y).map f') := by
    have a := Lies.apart (lies_sheaf o) (lies_sheaf (On.image p g)) d
    rw [Hom.map_map, move_sheaf, map_product_map _ _ a, sheaf_product a, sheaf_tens b (Invariant.bdl_perm g b')]
    exact ⟨by apart, rfl⟩
  have e1 := e (s.bdl h) (s.bdl h') o p
  have e2 := e (s.isBundleCondition h) (s.isBundleCondition h') o' p'
  exact ⟨g, e1.1, e2.1, _, inferInstance, _, _, P.tens h (s.copy g h').1, e1.2, by rw [τ.map_tens h (s.copy g h').1, (s.copy g h').2, e2.2]⟩

end Twin

variable [Places L]

theorem corank_tail_map {f : Mat ι κ} {N : L.Sub ι} (n : Neutral N) (i : N ⊓ ker f = ⊥) (l : F ≤ sheaf N) (v a) :
    Nat.card κ - tail (F.map f) v a = Nat.card ι - tail F v a := by
  have h := tail_map_of_neutral f n l (by rw [← sheaf_ker, ← sheaf_inf n.1 (by in_class), i]; simp) v a
  have i' : sat F ⊓ ker f = ⊥ := le_bot_iff.1 (i ▸ inf_le_inf_right _ ((le_sheaf_iff n.1).1 l))
  have := rk_exact f (sat F)
  simp only [sheafCorank, Hom.map_map, i', rk_bot] at h this; linarith

theorem tail_packed {Φ : L.Sub (ι ⊕ Unit)} (p : IsPacking Φ) (n : Neutral Φ) {S} (o : On S Φ) (hF : Lies Sᶜ F) (v a) :
    tail F v a = Nat.card ι * tail ((sheaf Φ ⊓ F.comap .fst).map .snd) v a := by
  have h1 := corank_tail_map n p.functional (inf_le_left (b := F.comap .fst)) v a
  have h2 := corank_tail_map n p.injective (inf_le_left (b := F.comap .fst)) v a
  obtain ⟨Q, q⟩ := p.source
  have r : Nat.card ι * rk Q = 1 := by
    simpa [p.functional, p.injective, q, p.target] using (rk_exact .fst Φ).trans (rk_exact .snd Φ).symm
  obtain ⟨i⟩ : Nonempty ι := (Nat.card_ne_zero.1 fun h => by simp [h] at r).1
  have e : Q = (Φ.map .fst).map (.pull fun _ => i) := by
    rw [q]; ext x
    exact ⟨fun h => ⟨fun _ => x (), mem_pow.2 fun _ => h, by simp⟩, by rintro ⟨y, h, rfl⟩; simpa using mem_pow.1 h i⟩
  have b : Bdl Q := e ▸ Bdl.map (Bdl.map n.1)
  have h3 := tail_sup_inf (lies_sheaf (show On S Q by rw [e]; in_class)) (Class.bot _) hF bot_le v a
  have h4 := tail_sheaf (⊥ : L.Sub ι) v a
  rw [map_inf_comap, ← sheaf_map _ n, q, sheaf_pow b, inf_comm _ F] at h1
  simp only [sheaf_bot, sheafCorank, Lax.map_bot, rk_bot, sub_zero] at h4
  simp only [bot_sup_eq, tail_sheaf, sheafCorank, sat_sheaf b, h4, Nat.card_unique, Nat.cast_one] at h3 h2
  linear_combination (Nat.card ι : ℝ) * (h2 - h1 - h3) + (Nat.card ι - tail F v a) * r

theorem exists_continuous_monotone_tail_le_integral {a b : ℝ} (ha : 0 ≤ a) (l : a < b) : ∃ g : ℝ≥0∞ → ℝ, Continuous g ∧ Monotone g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
    ∀ (I : L.Sheaf Unit) v, tail I v b ≤ ∫ x, g x ∂law I v ∧ ∫ x, g x ∂law I v ≤ tail I v a := by
  let T := ENNReal.truncateToReal (.ofReal b)
  have c : Continuous T := ENNReal.continuous_truncateToReal (by simp)
  have m : Monotone T := ENNReal.monotone_truncateToReal (by simp)
  have e {x} (h : 0 ≤ x) (h' : x ≤ b) : T (.ofReal x) = x := by
    simp [T, ENNReal.truncateToReal_eq_toReal, ENNReal.ofReal_le_ofReal h', h]
  have d := sub_pos.2 l
  let g x := max 0 ((T x - a) / (b - a))
  have cg : Continuous g := by fun_prop
  have g1 x : g x ≤ 1 := max_le zero_le_one ((div_le_one d).2 (by
    have := ENNReal.truncateToReal_le (t := .ofReal b) (by simp) (x := x)
    rw [ENNReal.toReal_ofReal (by linarith)] at this; linarith))
  refine ⟨g, cg, fun x y h => by have := m h; simp only [g]; gcongr, fun x => ⟨le_max_left .., g1 x⟩, fun I v => ?_⟩
  have i : Integrable g (law I v) := cg.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [tail, ← integral_indicator_one measurableSet_Ioi]
  refine ⟨integral_mono ((integrable_const 1).indicator measurableSet_Ioi) i (Set.indicator_le' (fun x h => ?_) fun _ _ => le_max_left ..),
    integral_mono i ((integrable_const 1).indicator measurableSet_Ioi) (Set.le_indicator (fun x _ => g1 x) fun x h => ?_)⟩
  · exact le_max_of_le_right ((one_le_div d).2 (by linarith [m (le_of_lt h), e (by linarith) le_rfl]))
  · exact max_le le_rfl (div_nonpos_of_nonpos_of_nonneg (by linarith [m (not_lt.1 h), e ha l.le]) d.le)

theorem integral_sub_le_share (f : Mat ι Unit) {Y : L.Sub ι} {J : L.Sheaf Unit} (b : Bdl Y) (h : Sheaf.Apart J (sheaf Y)) {g : ℝ≥0∞ → ℝ}
    (c : Continuous g) (m : Monotone g) (r : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (v : L.Place) :
    share (sheaf Y ⊓ J.comap f) v - (Nat.card ι - rk Y) - (∫ x, g x ∂law J v - ∫ x, g x ∂law ((sheaf Y).map f) v) ∈ Set.Icc (0 : ℝ) 1 := by
  have c1 := continuous_law J c
  have c2 := continuous_law ((sheaf Y).map f) c
  revert v
  refine (Measure.dense_of_ae (μ := volume) ((tail_inf_comap f b h).and (ae_tail_zero (sheaf Y ⊓ J.comap f)))).induction
    (fun v e => ?_) (isClosed_Icc.preimage (by fun_prop))
  set p := law ((sheaf Y).map f) v
  have ms : MeasurableSet {e : ℝ≥0∞ × ℝ≥0∞ | e.1 < e.2} := measurableSet_lt measurable_fst measurable_snd
  have i : ∀ {k : ℝ≥0∞ × ℝ≥0∞ → ℝ}, Continuous k → Integrable k (p.prod (law J v)) := fun c => c.integrable_of_hasCompactSupport (.of_compactSpace _)
  have i1 : Integrable ({e : ℝ≥0∞ × ℝ≥0∞ | e.1 < e.2}.indicator (1 : ℝ≥0∞ × ℝ≥0∞ → ℝ)) (p.prod (law J v)) := (integrable_const 1).indicator ms
  have : ∫ x, g x ∂law J v - ∫ x, g x ∂p = ∫ e, g e.2 - g e.1 ∂p.prod (law J v) := by
    rw [integral_sub (i (by fun_prop)) (i (by fun_prop)), integral_fun_snd, integral_fun_fst]; simp [p]
  rw [← e.2, e.1, add_sub_cancel_left, this, ← integral_indicator_one ms, ← integral_sub i1 (i (by fun_prop))]
  refine (convex_Icc 0 1).integral_mem isClosed_Icc (.of_forall fun e => ?_) (i1.sub (i (by fun_prop)))
  have := r e.1; have := r e.2
  obtain l | l := lt_or_ge e.1 e.2
  · have := m l.le; simp only [Set.indicator_apply, Set.mem_ofPred, l, Pi.one_apply]; grind
  · have := m l; simp only [Set.indicator_apply, Set.mem_ofPred, l.not_gt]; grind

variable (s : IsShift τ) {v v' : L.Place}
include s

theorem IsShift.amplifies : Amplifies (Twin τ) where
  sorted {I I'} r m k := by
    obtain ⟨S, hS, o, o'⟩ := Site.exists_large ((eventually_lies I).and (eventually_lies I'))
    obtain ⟨g, c, -⟩ := exists_copies ℕ Set.countable_empty hS hS (by simp)
    have e {I : L.Sheaf Unit} (o : Lies S I) v a : tail (sorted (fun i => move (g i) I) m k) v a = 1 - binTail (1 - tail I v a) m k :=
      tail_sorted ⟨_, fun i _ => Lies.image o (g i), fun _ _ _ l => c.pairwise l.ne⟩ (fun _ _ => by simp [tail]) k
    exact ⟨_, _, sorted_rel (Twin τ) .top .bot (Twin.sup s) (Twin.inf s) (fun i _ => r.move s (g i)) k, fun v a => ⟨e o v a, e o' v a⟩⟩
  mul r r' := by
    obtain ⟨g, a, a', t⟩ := r.exists_product s r'
    exact ⟨reindex (.punitProd _) _, reindex (.punitProd _) _, t.comap s _, by simp [law_product a, law_product a']⟩

theorem IsShift.concordant (H : ∀ {ι : Type} [Finite ι] {F F' : L.Sheaf ι}, Twin τ F F' → share F v = share F' v') : Concordant (Twin τ) v v' := by
  rintro _ _ J J' ⟨α, _, Y, f, h, rfl, rfl⟩ r a a' b b' ha la hb lb
  obtain ⟨S, hS, o, o'⟩ := Site.exists_large ((eventually_on Y).and (eventually_on (τ Y)))
  obtain ⟨T, hT, p, p'⟩ := Site.exists_large ((eventually_lies J).and (eventually_lies J'))
  obtain ⟨k, d⟩ := Site.exists_disjoint hT hS
  obtain ⟨g, c, m, u, e⟩ := exists_continuous_monotone_tail_le_integral (L := L) ha la
  obtain ⟨g', c', m', u', e'⟩ := exists_continuous_monotone_tail_le_integral (L := L) hb lb
  have h1 := (integral_sub_le_share f (s.bdl h) (Lies.apart (Lies.image p k) (lies_sheaf o) d.symm) c m u v).1
  have h2 := (integral_sub_le_share f (s.isBundleCondition h) (Lies.apart (Lies.image p' k) (lies_sheaf o') d.symm) c' m' u' v').2
  rw [law_move] at h1 h2
  linarith [H ((twin_sheaf h).fibre s f (r.move s k)), τ.rk_eq h, (e J v).1, (e ((sheaf Y).map f) v).2, (e' J' v').2, (e' ((sheaf (τ Y)).map f) v').1]

theorem IsShift.exists_ratio (H : ∀ {ι : Type} [Finite ι] {F F' : L.Sheaf ι}, Twin τ F F' → share F v = share F' v')
    {J J'} (r : Twin τ J J') {t : ℝ} (x : Crosses J t v) (x' : Crosses J' t v') :
    ∃ c > 0, ∀ {ι : Type} [Finite ι] {F F' : L.Sheaf ι}, Twin τ F F' → ∀ b, tail F v (c * b) = tail F' v' b := by
  obtain ⟨c, hc, e⟩ := (s.concordant H).exists_ratio s.amplifies r x x'
  refine ⟨c, hc, fun {ι} _ F F' r b => ?_⟩
  cases isEmpty_or_nonempty ι
  · have z (F : L.Sheaf ι) (v : L.Place) : law F v = 0 := Measure.measure_univ_eq_zero.1 (by simp)
    simp [tail, z]
  obtain ⟨Φ, p, n, h, f⟩ := s.packing ι
  obtain ⟨S, hS, o⟩ := exists_on Φ
  obtain ⟨T, hT, l, l'⟩ := Site.exists_large ((eventually_lies F).and (eventually_lies F'))
  obtain ⟨k, d⟩ := Site.exists_disjoint hT hS
  have h1 := tail_packed p n o (Lies.compl (Lies.image l k) d) v (c * b)
  have h2 := tail_packed p n o (Lies.compl (Lies.image l' k) d) v' b
  rw [e _ _ (((twin_sheaf h).fibre s .fst (r.move s k)).map .snd), f, ← h2] at h1
  simpa [tail] using h1

end GaussianFoundations.Graphs
