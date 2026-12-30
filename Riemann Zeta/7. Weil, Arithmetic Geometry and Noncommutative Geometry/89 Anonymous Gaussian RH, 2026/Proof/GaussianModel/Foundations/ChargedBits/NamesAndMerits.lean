-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.ChargedBits.ApproximateActions
import GaussianModel.Foundations.ChargedBits.Tilt
import GaussianModel.Foundations.ChargedBits.LexicographicMaximum

noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub Equiv Filter
variable {Γ : Rules} {n : ℕ}

/-- Term in the construction of names and merits. See `TestsBoundedBy.Term.countable`. -/
inductive Term (Γ : Rules) : ℕ → Type
  | bot {n : ℕ} : Term Γ n
  | graph : Γ.R → Term Γ 2
  | inf {n : ℕ} : Term Γ n → Term Γ n → Term Γ n
  | comap {n m : ℕ} : Mat (Fin n) (Fin m) → Term Γ m → Term Γ n
  | perm {n : ℕ} : Perm Site → Term Γ n → Term Γ n
  | name {n : ℕ} (D : Fin n → Γ.𝒟.group) (m : Bool → ℕ) (S : ∀ b, Term Γ (m b)) (p : ∀ b, Mat (Fin (m b)) (Fin n)) (a : NNReal) (w β : ℝ) :
    0 < β → Term Γ n

/-- Structure for names and merits with fields including `n`, `D`, `m`, `S`. See `TestsBoundedBy.Term.eval_congr`. -/
structure Name (Γ : Rules) where
  /-- Field of `Name` used by `TestsBoundedBy.Term.eval_congr`, `TestsBoundedBy.IndexedApproximation.exists_rename`. -/
  n : ℕ
  /-- Field of `Name` used by `TestsBoundedBy.Name.term`, `TestsBoundedBy.IndexedApproximation.tilt`. -/
  D : Fin n → Γ.𝒟.group
  /-- Field of `Name` used by `TestsBoundedBy.IndexedApproximation.degreeRankFunctional_eq`, `TestsBoundedBy.Name.term`. -/
  m : Bool → ℕ
  /-- Field of `Name` used by `TestsBoundedBy.IndexedApproximation.degreeRankFunctional_eq`, `TestsBoundedBy.Name.term`. -/
  S (b) : Term Γ (m b)
  /-- Field of `Name` used by `TestsBoundedBy.IndexedApproximation.degreeRankFunctional_eq`, `TestsBoundedBy.Name.term`. -/
  p (b) : Mat (Fin (m b)) (Fin n)
  /-- Field of `Name` used by `TestsBoundedBy.IndexedApproximation.degreeRankFunctional_eq`, `TestsBoundedBy.Name.term`. -/
  a : NNReal
  /-- Field of `Name` used by `TestsBoundedBy.Name.term`, `TestsBoundedBy.IndexedApproximation.tilt`. -/
  w : ℝ
  /-- Field of `Name` used by `TestsBoundedBy.IndexedApproximation.max_X`, `TestsBoundedBy.IndexedApproximation.degreeRankFunctional_eq`. -/
  β : ℝ
  pos : 0 < β

/-- `.name r.D r.m r.S r.p r.a r.w r.β r.pos`, as used in `TestsBoundedBy.Term.eval_congr`, `TestsBoundedBy.IndexedApproximation.map_val_mem_closure`. -/
def Name.term (r : Name Γ) : Term Γ r.n := .name r.D r.m r.S r.p r.a r.w r.β r.pos

theorem exists_more (S : Set Site) : ∃ A : Set Site, S.Countable → A.Countable ∧
    ∀ {L : Lin} [Sited L] {n} (X : L.Sub (Fin n)), ∃ g : Perm Site, (∀ s ∈ S, g s = s) ∧ On A (perm g X) := by
  by_cases c : S.Countable; swap; simp [c]
  obtain ⟨u, i, h⟩ := Site.exists_new ℕ c
  refine ⟨S ∪ .range u, fun _ => ⟨c.union (Set.countable_range u), fun X => ?_⟩⟩
  obtain ⟨T, c', d, o⟩ := exists_on_union S X
  obtain ⟨f, j⟩ := Set.countable_iff_exists_injOn.1 c'
  obtain ⟨k, e⟩ := Site.exists_extend c' (i.comp_injOn j)
  obtain ⟨g, a, b⟩ := Site.exists_glue₂ c c' 1 k d (Set.disjoint_right.2 (Set.forall_mem_image.2 fun s m => by simp [e s m, h]))
  exact ⟨g, a, On.mono (On.image o g) (Set.image_subset_iff.2 fun s m => m.imp (fun m => by rwa [a s m]) fun m => by simp [b s m, e s m])⟩

/-- In the treatment of names and merits, `more` denotes `(exists_more S).choose`. -/
def more (S : Set Site) : Set Site := (exists_more S).choose

namespace Term

/-- Construction for names and merits used in `TestsBoundedBy.Term.eval_congr`, `TestsBoundedBy.Stage.key`. -/
def size : ∀ {n}, Term Γ n → ℕ
  | _, .bot | _, .graph _ => 0
  | _, .inf s t => s.size + t.size
  | _, .comap _ t | _, .perm _ t => t.size
  | _, .name _ _ S .. => (S true).size + (S false).size + 1

/-- Construction for names and merits used in `TestsBoundedBy.Term.countable`, `TestsBoundedBy.IndexedApproximation.on_val`. -/
def supp : ∀ {n}, Term Γ n → Set Site
  | _, .bot => ∅
  | _, .graph a => (Γ.exists_on a).choose
  | _, .inf s t => s.supp ∪ t.supp
  | _, .comap _ t => t.supp
  | _, .perm g t => g '' t.supp
  | _, .name _ _ S .. => more (⋃ b, (S b).supp)

theorem countable (t : Term Γ n) : t.supp.Countable := by
  induction t with
  | name _ _ _ _ _ _ _ _ h => exact ((exists_more _).choose_spec (Set.countable_iUnion h)).1
  | perm g _ h => exact h.image g
  | graph => exact Finset.countable_toSet _
  | _ => simp [supp, *]

/-- Construction for names and merits used in `TestsBoundedBy.Term.eval_congr`, `TestsBoundedBy.IndexedApproximation.val`. -/
@[simp] def eval (ω : Approx Γ) (X : ∀ r : Name Γ, ω.L.Sub (Fin r.n)) : ∀ {n}, Term Γ n → ω.L.Sub (Fin n)
  | _, .bot => ⊥
  | _, .graph a => (ω.graph a).comap (.pull (Sum.elim (fun _ => 0) fun _ => 1))
  | _, .inf s t => s.eval ω X ⊓ t.eval ω X
  | _, .comap f t => (t.eval ω X).comap f
  | _, .perm g t => Sited.perm g (t.eval ω X)
  | n, .name D m S p a w β h => X ⟨n, D, m, S, p, a, w, β, h⟩

theorem eval_congr {ω : Approx Γ} {X Y} (t : Term Γ n) (h : ∀ r : Name Γ, r.term.size ≤ t.size → X r = Y r) : t.eval ω X = t.eval ω Y := by
  induction t with
  | inf s t a b => rw [eval, eval, a fun r l => h r (by rw [size]; omega), b fun r l => h r (by rw [size]; omega)]
  | comap _ _ a | perm _ _ a => rw [eval, eval, a h]
  | name D m S p a w β q => exact h ⟨_, D, m, S, p, a, w, β, q⟩ le_rfl
  | _ => rfl

end Term

/-- Structure for names and merits with fields `good`, `X`, `bd_X`, `on_X`. See `TestsBoundedBy.IndexedApproximation.max_X`. -/
structure IndexedApproximation (Γ : Rules) extends Approx Γ where
  good : toApprox.Good
  /-- Field of `IndexedApproximation` used by `TestsBoundedBy.IndexedApproximation.max_X`, `TestsBoundedBy.IndexedApproximation.eventually_degreeRankFunctional_le`. -/
  X (r : Name Γ) : L.Sub (Fin r.n)
  bd_X (r) : Bd (X r)
  on_X (r) : On r.term.supp (X r)

/-- `Option (Name Γ)`, as used in `TestsBoundedBy.Stage.not_lt_first`, `TestsBoundedBy.IndexedApproximation.max_X`. -/
def Stage (Γ : Rules) := Option (Name Γ)

/-- `none`, as used in `TestsBoundedBy.Stage.not_lt_first`. -/
def Stage.first : Stage Γ := none
/-- `some r`, as used in `TestsBoundedBy.IndexedApproximation.exists_rename`, `TestsBoundedBy.IndexedApproximation.eventually_degreeRankFunctional_le`. -/
def Name.stage (r : Name Γ) : Stage Γ := some r
/-- In the treatment of names and merits, `key` denotes `toLex (Option.elim i 0 (·.term.size), embeddingToCardinal i)`. -/
def Stage.key (i : Stage Γ) : ℕ ×ₗ Cardinal := toLex (Option.elim i 0 (·.term.size), embeddingToCardinal i)

instance : LinearOrder (Stage Γ) := .lift' Stage.key fun _ _ h => embeddingToCardinal.injective congr((ofLex $h).2)
instance : WellFoundedLT (Stage Γ) := StrictMono.wellFoundedLT (f := Stage.key) fun _ _ => id

theorem Stage.not_lt_first (i : Stage Γ) : ¬i < .first := fun h => by
  obtain _ | r := i; exacts [lt_irrefl _ h, Nat.not_succ_le_zero _ (Prod.Lex.monotone_fst _ _ h.le)]

namespace IndexedApproximation
variable (ω : IndexedApproximation Γ) (r : Name Γ)

/-- `t.eval ω.toApprox ω.X`, as used in `TestsBoundedBy.IndexedApproximation.on_val`, `TestsBoundedBy.IndexedApproximation.bd_val`. -/
abbrev val (t : Term Γ n) : ω.L.Sub (Fin n) := t.eval ω.toApprox ω.X

theorem on_val (t : Term Γ n) : On t.supp (ω.val t) := by
  induction t with
  | bot => exact (On _).bot
  | graph a => exact (On _).comap (ω.on_graph (Γ.exists_on a).choose_spec)
  | inf _ _ a b => exact (On _).inf (On.inl a) (On.inr b)
  | comap _ _ a => exact (On _).comap a
  | perm g _ a => exact On.image a g
  | name D m S p a w β q => exact ω.on_X ⟨_, D, m, S, p, a, w, β, q⟩

theorem bd_val (t : Term Γ n) : Bd (ω.val t) := by
  induction t with
  | bot => exact Bd.bot
  | graph a => exact Bd.comap (ω.bd_graph a)
  | inf _ _ a b => exact Bd.inf a b
  | comap _ _ a => exact Bd.comap a
  | perm g _ a => exact bd_perm g a
  | name D m S p a w β q => exact ω.bd_X ⟨_, D, m, S, p, a, w, β, q⟩

/-- Construction for names and merits used in `TestsBoundedBy.IndexedApproximation.degreeRankFunctional_eq`, `TestsBoundedBy.IndexedApproximation.exists_degreeRankFunctional_le`. -/
def degreeRankFunctional (Y : ω.L.Sub (Fin r.n)) : ℝ := dg r.D Y + r.a * ∑ b, rk (ω.val (r.S b) ⊓ Y.comap (r.p b)) + r.w * rk Y + r.β * rk Y ^ 2

/-- Construction for names and merits used in `TestsBoundedBy.IndexedApproximation.max_X`, `TestsBoundedBy.IndexedApproximation.degreeRankFunctional_eq`. -/
def tilt : Tilt Γ.𝒟 ω.L (Fin r.n) := ⟨r.D, fun b => (ω.val (r.S b)).map (r.p b), r.a, r.w⟩

theorem degreeRankFunctional_eq (Y) : ω.degreeRankFunctional r Y = (ω.tilt r).val Y + r.a * ∑ b, rk (ω.val (r.S b) ⊓ ker (r.p b)) + r.β * rk Y ^ 2 := by
  have e b : rk (ω.val (r.S b) ⊓ Y.comap (r.p b)) = rk (ω.val (r.S b) ⊓ ker (r.p b)) + rk (Y ⊓ (ω.val (r.S b)).map (r.p b)) := by
    rw [← rk_exact (r.p b), map_inf_comap, inf_assoc, inf_eq_right.2 (Lin.Sub.comap_mono (r.p b) (bot_le (a := Y))), inf_comm Y]
  simp only [degreeRankFunctional, tilt, Tilt.val, e, Fintype.sum_bool]; ring

theorem exists_degreeRankFunctional_le : ∃ M, ∀ ω : IndexedApproximation Γ, Err ω.L 1 → ∀ Y, Bd Y → ω.degreeRankFunctional r Y ≤ M :=
  ⟨(spread r.D + 1) * Nat.card (Fin r.n) + r.a * ∑ b, (Nat.card (Fin (r.m b)) : ℝ) + |r.w| * Nat.card (Fin r.n) + r.β * Nat.card (Fin r.n) ^ 2,
    fun ω e Y h => by
      have := r.pos
      unfold degreeRankFunctional; grw [e.subDegree_le_spread_mul_card r.D h]; gcongr <;> simp only [rk_le_card, le_abs_self, rk_nonneg]⟩

/-- Construction for names and merits used in `TestsBoundedBy.IndexedApproximation.max_X`, `TestsBoundedBy.IndexedApproximation.exists_rename`. -/
def score : Stage Γ → IndexedApproximation Γ → ℝ
  | none, ω => -∑' k, ω.fine k
  | some r, ω => ω.degreeRankFunctional r (ω.X r)

/-- `⨅ ε > 0, 𝓟 {ω | Err ω.L ε}`, as used in `TestsBoundedBy.IndexedApproximation.max_X`, `TestsBoundedBy.IndexedApproximation.exists_rename`. -/
def sharp : Filter (IndexedApproximation Γ) := ⨅ ε > 0, 𝓟 {ω | Err ω.L ε}

theorem eventually_err {ε : ℝ} (p : 0 < ε) : ∀ᶠ ω : IndexedApproximation Γ in sharp, Err ω.L ε := le_principal_iff.1 (iInf₂_le ε p)

theorem exists_rename (Y : ∀ ω : IndexedApproximation Γ, ω.L.Sub (Fin r.n)) (h : ∀ ω, Bd (Y ω)) : ∃ u : IndexedApproximation Γ → IndexedApproximation Γ, Tendsto u sharp sharp ∧
    (∀ i < r.stage, ∀ ω, score i (u ω) = score i ω) ∧ ∀ ω, score r.stage (u ω) = ω.degreeRankFunctional r (Y ω) := by
  classical
  choose g f o using fun ω => ((exists_more _).choose_spec (Set.countable_iUnion fun b => (r.S b).countable)).2 (Y ω)
  let u (ω : IndexedApproximation Γ) : IndexedApproximation Γ := { ω with
    X := Function.update ω.X r (perm (g ω) (Y ω))
    bd_X := (Function.forall_update_iff ω.X fun _ X => Bd X).2 ⟨bd_perm _ (h ω), fun s _ => ω.bd_X s⟩
    on_X := (Function.forall_update_iff ω.X fun r X => On r.term.supp X).2 ⟨o ω, fun s _ => ω.on_X s⟩ }
  have e (ω : IndexedApproximation Γ) (s : Name Γ) (l : s.stage ≤ r.stage) b Z :
      (s.S b).eval ω.toApprox (Function.update ω.X r Z) = (s.S b).eval ω.toApprox ω.X :=
    Term.eval_congr _ fun k m => Function.update_of_ne (fun x => by
      have : (s.S true).size + (s.S false).size + 1 ≤ r.term.size := Prod.Lex.monotone_fst _ _ l
      subst x; cases b <;> omega) ..
  refine ⟨u, tendsto_iInf_iInf fun _ => tendsto_iInf_iInf fun _ => tendsto_principal_principal.2 fun _ h => h, ?_, fun ω => ?_⟩
  · rintro (_ | s) l ω; rfl
    simp only [score, degreeRankFunctional, u, val, e ω s l.le, Function.update_of_ne (show s ≠ r from fun x => l.ne (x ▸ rfl))]
  · have k b : rk (ω.val (r.S b) ⊓ (perm (g ω) (Y ω)).comap (r.p b)) = rk (ω.val (r.S b) ⊓ (Y ω).comap (r.p b)) := by
      rw [← (perm (g ω)).rk_eq (_ ⊓ (Y ω).comap _), Hom.map_inf, Hom.map_comap, On.fixed (ω.on_val _) fun s m => f ω s (Set.mem_iUnion.2 ⟨b, m⟩)]
    simp only [score, Name.stage, degreeRankFunctional, u, val, e ω r le_rfl, Function.update_self, degreePerm _ _ (h ω), k, Emb.rk_eq]

variable {ω}

theorem eventually_degreeRankFunctional_le (h : Optimal sharp score ω) {c} (l : ω.degreeRankFunctional r (ω.X r) < c) :
    ∀ᶠ B in lexNearMaxFilter sharp score ω r.stage, ∀ Y, Bd Y → B.degreeRankFunctional r Y ≤ c := by
  have (B : IndexedApproximation Γ) : ∃ Y, Bd Y ∧ (B.degreeRankFunctional r Y ≤ c → ∀ Y, Bd Y → B.degreeRankFunctional r Y ≤ c) := by
    by_cases! x : ∀ Y, Bd Y → B.degreeRankFunctional r Y ≤ c
    exacts [⟨⊥, Bd.bot, fun _ => x⟩, x.imp fun _ x => ⟨x.1, fun y => (x.2.not_ge y).elim⟩]
  choose Y b H using this
  obtain ⟨u, t, e, k⟩ := exists_rename r Y b
  exact ((tendsto_lexNearMaxFilter _ _ ω _ t e).eventually (h r.stage c l)).mono fun B m => H B (k B ▸ m)

theorem degreeRankFunctional_le_of_optimal [Exact ω.L] (h : Optimal sharp score ω) {Y} (b : Bd Y) : ω.degreeRankFunctional r Y ≤ ω.degreeRankFunctional r (ω.X r) := by
  have : pure ω ≤ lexNearMaxFilter sharp score ω r.stage := by
    simp only [lexNearMaxFilter, sharp, le_inf_iff, le_iInf_iff, le_principal_iff]
    exact ⟨fun _ p => Exact.err.mono p.le, fun _ _ _ => le_of_lt⟩
  exact le_of_forall_gt_imp_ge_of_dense fun c l => this (eventually_degreeRankFunctional_le r h l) Y b

theorem max_X [Exact ω.L] (h : Optimal sharp score ω) : (ω.tilt r).Max (-(2 * r.β * rk (ω.X r))) (ω.X r) := ⟨ω.bd_X r, fun Y b => by
  have := degreeRankFunctional_le_of_optimal r h b
  rw [degreeRankFunctional_eq, degreeRankFunctional_eq] at this; linarith [mul_nonneg r.pos.le (sq_nonneg (rk Y - rk (ω.X r)))]⟩

end IndexedApproximation
end GaussianFoundations.TestsBoundedBy
