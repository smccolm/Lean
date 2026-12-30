-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Limit.SubquotientEmbeddings
import GaussianModel.Foundations.Limit.Slopes
import GaussianModel.Foundations.Limit.Sorting

namespace GaussianFoundations.Limit
open Filter Topology Lin.Sub
variable {L K : Lin} [World L] [Ranked K] {ι κ : Type} [Finite ι] [Finite κ] {X R' R : L.Sub ι} {Y : L.Sub κ} {B T B' T' B₂ T₂ : L.Sub Unit}
  {A : Set Site} {w a m : ℝ}

theorem exists_perm_on (u : ¬A.Countable) (x : On A X) (Y : L.Sub κ) : ∃ g, perm g X = X ∧ On A (perm g Y) := by
  obtain ⟨S, l, s, x⟩ := On.exists_countable x
  obtain ⟨T, t, y⟩ := exists_on Y
  obtain ⟨g, f, m⟩ := exists_into (F := A) s t fun h => u ((h.countable.union s).mono (by simp))
  exact ⟨g, On.fixed x f, On.mono (On.image y g) (m.trans (by grind))⟩

theorem mem_closure_on (u : ¬A.Countable) (x : On A X) : X ∈ closure {Z | Bdl Z ∧ On A Z} := Metric.mem_closure_iff.2 fun ε e => by
  obtain ⟨Z, b, d⟩ := (Degrees.dense (L := L)).exists_dist_lt X e
  obtain ⟨g, f, o⟩ := exists_perm_on u x Z
  exact ⟨_, ⟨Invariant.bdl_perm g b, o⟩, by rwa [← f, Emb.dist_eq]⟩

theorem rk_ind (l : B ≤ T) (X : L.Sub ι) : rk (X ⊓ T.pow ι) - rk (X ⊓ B.pow ι) = rk (ind B T X) - rk (B.pow ι) := by
  rw [ind, sup_comm, ← exc, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (pow_mono (κ := ι) l)]

theorem deg_pow_neutral (D : ι → L.Div) (n : Neutral B) : deg D (B.pow ι) = rk B * deg D ⊤ := by
  have := Fintype.ofFinite ι
  simp [deg, vol_pow, vol_top, (Neutral.pow n).2]

/-- Conditions for conditioning with fields including `b`, `t`, `b'`, `t'`. See `Limit.Times.size`. -/
structure Times (A : Set Site) (B T B' T' B₂ T₂ : L.Sub Unit) : Prop where
  b : On A B
  t : On A T
  b' : On Aᶜ B'
  t' : On Aᶜ T'
  nb : Neutral B
  nt : Neutral T
  nb' : Neutral B'
  nt' : Neutral T'
  le : B ≤ T
  le' : B' ≤ T'
  bot : B₂ = T ⊓ B' ⊔ B ⊓ T'
  top : T₂ = T ⊓ T'

namespace Times
variable (h : Times A B T B' T' B₂ T₂)
include h

theorem rk_bot : rk B₂ = rk T * rk B' + rk B * (rk T' - rk B') :=
  h.bot ▸ isProduct_inf.rk_sup (On.indep_compl h.b h.t') (On.indep_compl h.b h.b') (On.indep_compl h.t h.b') h.le h.le'

theorem size : rk T₂ - rk B₂ = (rk T - rk B) * (rk T' - rk B') := by rw [h.rk_bot, h.top, (On.indep_compl h.t h.t').rk_inf]; ring

theorem ind_eq (x : On A X) : ind B₂ T₂ X = ind B T X ⊓ T'.pow ι ⊔ T.pow ι ⊓ B'.pow ι := by
  obtain ⟨b, t, -, t', -, -, -, -, -, -, rfl, rfl⟩ := h
  rw [ind, ind, sup_inf_pow (by indep) (by indep)]; simp only [Lin.Sub.pow_sup, Lin.Sub.pow_inf]; ac_rfl

theorem rk_ind (x : On A X) : rk (ind B₂ T₂ X) - rk (B₂.pow ι) = (rk T' - rk B') * (rk (ind B T X) - rk (B.pow ι)) := by
  have i := mem_ind h.b h.t x
  rw [h.ind_eq x, sup_comm, isProduct_inf_pow.rk_sup (On.indep_compl i h.t') (On.indep_compl i h.b') (On.indep_compl ((On A).pow h.t) h.b')
    (ind_le h.le) h.le']
  simp only [rk_pow, h.rk_bot]; ring

theorem deg_ind (D : ι → L.Div) (x : On A X) (b : Bdl X) :
    deg D (ind B₂ T₂ X) - deg D (B₂.pow ι) = (rk T' - rk B') * (deg D (ind B T X) - deg D (B.pow ι)) := by
  have key {X : L.Sub ι} (x : On A X) (b : Bdl X) := (twisted_slopes_add_pow_of_indep D ⟨mem_ind h.nb.1 h.nt.1 b, Bdl.pow h.nt.1, ind_le h.le⟩ ⟨h.nb'.1, h.nt'.1, h.le'⟩
    (On.indep_compl ((On A).prod (mem_ind h.b h.t x) ((On A).pow h.t)) ((On _).prod h.b' h.t'))).degree_eq
  have p := key x b; have q := key (On A).bot Bdl.bot
  rw [← h.ind_eq x] at p; rw [← h.ind_eq (On A).bot] at q
  simp only [deg_zero, h.nb'.2, h.nt'.2] at p q
  simp only [ind, bot_inf_eq, sup_bot_eq] at q; linarith

theorem ht_ind (x : On A X) (b : Bdl X) : ht (ind B₂ T₂ X) = (rk T' - rk B') * ht (ind B T X) := by
  have n : Neutral B₂ := h.bot ▸ Neutral.sup (Neutral.inf h.nt h.nb') (Neutral.inf h.nb h.nt')
  simpa [(Neutral.pow n).2, (Neutral.pow h.nb).2] using h.deg_ind 0 x b

theorem vol_ind (u : ¬A.Countable) (D : ι → L.Div) (x : On A X) :
    vol D (ind B₂ T₂ X) - vol D (B₂.pow ι) = (rk T' - rk B') * (vol D (ind B T X) - vol D (B.pow ι)) := by
  have := continuous_vol D
  refine Set.EqOn.closure (f := fun X => vol D (ind B₂ T₂ X) - _) (g := fun X => _ * (vol D (ind B T X) - _)) (fun X x => ?_)
    (by fun_prop) (by fun_prop) (mem_closure_on u x)
  have := h.deg_ind D x.2 x.1
  have p := h.ht_ind (X := (⊥ : L.Sub ι)) (On A).bot Bdl.bot
  simp only [ind, bot_inf_eq, sup_bot_eq] at p
  simp only [deg] at this ⊢; linarith [h.ht_ind x.2 x.1]

theorem induces {P : Class L} {π : ∀ {ι : Type} [Finite ι], L.Sub ι → K.Sub ι} (i : Induces P B₂ T₂ π) (l : On A ≤ P) : Induces (On A) B T π := by
  have p := mul_ne_zero_iff.1 (h.size ▸ i.pos.ne')
  refine ⟨h.b, h.t, h.le.lt_of_ne fun e => p.1 (by simp [e]), fun x y => i.le_comap (l x) (l y), fun {ι _ X} x => mul_left_cancel₀ p.2 ?_, fun f X x t => ?_⟩
  · rw [Limit.rk_ind h.le, ← h.rk_ind x, ← Limit.rk_ind i.lt.le, ← i.rk_eq (l x), h.size]; ring
  rw [← i.inf_top (l x), ← i.map f (P.inf (l x) (P.pow i.top)) inf_le_right, ← i.inf_top (P.map (l x)), h.top]
  simp only [Lin.Sub.pow_inf, ← inf_assoc, inf_eq_left.2 t, inf_eq_left.2 (map_le_iff.2 (t.trans (pow_le_comap _ f))), map_inf_pow (On.indep_compl x h.t')]

theorem bound {D} (k : Bound D w a R' R (m + deg D (B.pow ι) + w * rk (B.pow ι))) (p : 0 ≤ a) (r' : On A R') (r : On A R)
    (l' : R' ≤ T.pow ι) (l : B.pow ι ≤ R) (x : Bdl X) (u : B₂.pow ι ≤ X) (v : X ≤ T₂.pow ι) :
    deg D X - deg D (B₂.pow ι) + w * (rk X - rk (B₂.pow ι)) ≤ (rk T' - rk B') * m + a * (exc X (ind B₂ T₂ R) + exc (ind B₂ T₂ R') X) := by
  have r₂ := h.rk_bot
  obtain ⟨b, t, b', t', nb, nt, nb', nt', le, le', e, rfl⟩ := h
  have e' : B₂.pow ι = T.pow ι ⊓ B'.pow ι ⊔ B.pow ι ⊓ T'.pow ι := by simp only [e, Lin.Sub.pow_sup, Lin.Sub.pow_inf]
  have le₂ := pow_mono (κ := ι) le'
  simp only [ind, Lin.Sub.pow_inf] at v ⊢
  rw [deg_pow_neutral D nb, rk_pow] at k
  have key := k.layer p r' r b' t' le' (Bdl.sup x (Bdl.pow nb'.1)) le_sup_right (by order)
  have d := deg_sup_add_inf D x (Bdl.pow nb'.1); have s := rk_sup_add_inf X (B'.pow ι)
  rw [show X ⊓ B'.pow ι = (T ⊓ B').pow ι by rw [Lin.Sub.pow_inf]; order] at d s
  rw [deg_pow_neutral D nb', deg_pow_neutral D (Neutral.inf nt nb')] at d
  rw [deg_pow_neutral D (B := B₂) (by rw [e]; in_class)]
  simp only [rk_pow, (On.indep_compl t b').rk_inf, r₂] at d s ⊢
  have e₁ : exc (X ⊔ B'.pow ι) (R ⊔ B'.pow ι) ≤ exc X (B₂.pow ι ⊔ R ⊓ (T.pow ι ⊓ T'.pow ι)) :=
    (excess_sup_le₂ ..).trans (by rw [excess_eq_zero₂.2 le_sup_right, add_zero]; exact excess_mono₃ le_rfl (by order))
  have e₂ : exc (R' ⊓ T'.pow ι) (X ⊔ B'.pow ι) ≤ exc (B₂.pow ι ⊔ R' ⊓ (T.pow ι ⊓ T'.pow ι)) X := excess_mono₃ (by order) le_sup_left
  linear_combination key + d - w * s + a * (e₁ + e₂)

omit h in
omit [World L] in
theorem pow_tens (B T : L.Sub Unit) : (B.pow ι).tens (T.pow κ) = (B ⊓ T).pow (ι × κ) := by simp [tens, Lin.Sub.pow_inf]

theorem bot_pow : B₂.pow (ι × κ) = (B.pow ι).tens (T'.pow κ) ⊔ (T.pow ι).tens (B'.pow κ) := by
  rw [pow_tens, pow_tens, h.bot, Lin.Sub.pow_sup, sup_comm]

variable (u : B.pow ι ≤ X) (v : X ≤ T.pow ι) (u' : B'.pow κ ≤ Y) (v' : Y ≤ T'.pow κ)
include u v u' v'

theorem bot_inf_tens : B₂.pow (ι × κ) ⊓ X.tens Y = (B.pow ι).tens Y ⊔ X.tens (B'.pow κ) := by
  rw [show X.tens Y = X.tens (T'.pow κ) ⊓ (T.pow ι).tens Y by simp [← tens_inf, v, v'], h.bot_pow, ← inf_assoc,
    sup_inf_assoc_of_le _ (tens_mono u le_rfl), sup_comm, sup_inf_assoc_of_le _ (inf_le_left.trans (tens_mono le_rfl u')), sup_comm]
  simp [← tens_inf, v, v', u.trans v, u'.trans v']

theorem bot_sup_tens : B₂.pow (ι × κ) ⊔ X.tens Y = (B₂.pow _ ⊔ X.tens (T'.pow κ)) ⊓ (B₂.pow _ ⊔ (T.pow ι).tens Y) := by
  rw [sup_inf_assoc_of_le _ le_sup_left, h.bot_pow, sup_assoc _ _ ((T.pow ι).tens Y), sup_eq_right.2 (tens_mono (le_refl (T.pow ι)) u'), inf_comm,
    sup_inf_assoc_of_le _ (tens_mono u le_rfl), ← tens_inf, inf_eq_right.2 v, inf_eq_left.2 v']
  order

theorem deg_bot_sup (D : ι → L.Div) (E : κ → L.Div) (x : On A X) (y : On Aᶜ Y) (a : Bdl X) (b : Bdl Y) {Z : L.Sub (ι × κ)} (z : Bdl Z)
    (l : B₂.pow (ι × κ) ⊓ X.tens Y ≤ Z) (l' : Z ≤ X.tens Y) : letI d := deg fun p : ι × κ => D p.1 + E p.2
    d (B₂.pow _ ⊔ Z) - d (B₂.pow _) = d Z - d (B₂.pow _ ⊓ X.tens Y) := by
  have e := h.bot_pow (ι := ι) (κ := κ); have i := h.bot_inf_tens u v u' v'; have j := h.bot_inf_tens u v (u'.trans v') le_rfl
  obtain ⟨_, _, _, _, ⟨_, -⟩, ⟨_, -⟩, ⟨_, -⟩, ⟨t', -⟩, -, -, -, -⟩ := h
  have n : Bdl (B₂.pow (ι × κ)) := by rw [e]; in_class
  have s {X' X : L.Sub ι} {Y' Y : L.Sub κ} (l : X' ≤ X) (k : Y' ≤ Y) (x' : On A X') x y' y a' a b' b := (World.slopes_tens D E x' x y' y a' a b' b l k).1
  have m {X Y : L.Sub (ι × κ)} := deg_sup_add_inf (X := X) (Y := Y) fun p => D p.1 + E p.2
  have p := m n z; have q := m (Bdl.sup n z) (Bdl.tens a b); have r := m (Bdl.sup n (Bdl.tens a b)) (Bdl.tens a (Bdl.pow t'))
  have := tens_mono u (le_refl (T'.pow κ)); have := tens_mono (le_refl X) u'; have k := tens_mono (le_refl X) v'
  rw [show B₂.pow _ ⊓ Z = B₂.pow _ ⊓ X.tens Y by order] at p
  rw [sup_assoc, sup_eq_right.2 l', show (B₂.pow _ ⊔ Z) ⊓ X.tens Y = Z by rw [sup_comm, sup_inf_assoc_of_le _ l', sup_eq_left.2 l]] at q
  rw [show B₂.pow _ ⊔ X.tens Y ⊔ X.tens (T'.pow κ) = X.tens (T'.pow κ) ⊔ (T.pow ι).tens (B'.pow κ) by order,
    show (B₂.pow _ ⊔ X.tens Y) ⊓ X.tens (T'.pow κ) = (B.pow ι).tens (T'.pow κ) ⊔ X.tens Y by rw [sup_comm, sup_inf_assoc_of_le _ k, j]; order,
    s v (u'.trans v'), s u v'] at r
  have e := congrArg (deg fun p : ι × κ => D p.1 + E p.2) e; have i := congrArg (deg fun p : ι × κ => D p.1 + E p.2) i
  rw [s (u.trans v) (u'.trans v')] at e; rw [s u u'] at i
  linarith
  all_goals in_class

end Times
end GaussianFoundations.Limit
