-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Fibres.Packings
import GaussianModel.Foundations.Fibres.FlatFamilies
import GaussianModel.Foundations.RiemannRoch.Basic
import GaussianModel.Foundations.Slopes.FiniteProducts

noncomputable section
namespace GaussianFoundations.Fibres
open Lin.Sub Sheaf Filter Topology Finset Equiv
variable {L F : Lin} [World L] [Tensor F] {ι α : Type} [Finite ι]

theorem ht_sorted_le {B : ℕ → L.Sub Unit} {p e : ℝ} (b : ∀ i, Bdl (B i)) (I : Pairwise fun i j => Indep (B i) (B j))
    (hp : ∀ i, rk (B i) = p) (he : ∀ i, ht (B i) = e) (m r : ℕ) : ht (sorted B (m + 1) r) ≤ (m + 1) * (1 - binTail p m r) * e := by
  have p0 : 0 ≤ p := hp 0 ▸ rk_nonneg _
  have p1 : p ≤ 1 := hp 0 ▸ rk_le_one _
  have e0 : 0 ≤ e := he 0 ▸ ht_nonneg (b 0)
  have step m r : ht (sorted B (m + 1) (r + 1)) ≤
      (1 - p) * ht (sorted B m (r + 1)) + p * ht (sorted B m r) + (1 - binTail p m (r + 1)) * e := by
    simp only [← rk_sorted I hp, sorted_eq_atLeast (I.set_pairwise _)]
    rw [range_add_one, ht_atLeast_insert (fun i _ => b i) notMem_range_self (b m) fun i h => I (mem_range.1 h).ne, hp, he]
    gcongr; exact rk_le_one _
  induction m generalizing r with
  | zero => cases r <;> [simp; exact (step ..).trans (by cases ‹ℕ› <;> simp)]
  | succ m ih =>
    cases r; · simp
    grw [step, ih, ih]
    · rw [binTail_succ]; push_cast; linarith
    · linarith

theorem exists_level {p ε : ℝ} (e : ℝ) (e0 : 0 ≤ e) (hε : 0 < ε) (l : ε ≤ p) (p1 : p ≤ 1) : ∃ m r : ℕ, (p - ε) * (m + 1) ≤ r ∧ r ≤ m + 1 ∧
    1 - binTail p (m + 1) r ≤ ε ∧ (m + 1) * (1 - binTail p m r) * e ≤ ε := by
  have t : Tendsto (fun m : ℕ => (m + 1) * Real.exp (-2 * (ε / 2) ^ 2 * m) * e) atTop (𝓝 0) := by
    have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (2 * (ε / 2) ^ 2) (by positivity)).comp tendsto_natCast_atTop_atTop
    simpa [add_mul] using (this.add (tendsto_hoeffding (half_pos hε))).mul_const e
  obtain ⟨m, h, h', big⟩ := ((t.eventually_le_const hε).and <|
    (((tendsto_hoeffding hε).comp (tendsto_add_atTop_nat 1)).eventually_le_const hε).and <|
    (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop 2).exists
  have c := (Nat.ceil_lt_add_one (a := (p - ε) * (m + 1)) (mul_nonneg (by linarith) (by positivity))).le
  refine ⟨m, _, Nat.le_ceil _, Nat.ceil_le.2 ?_, (one_sub_binTail_hoeffding (by linarith) p1 hε.le (by simpa using c)).trans h', ?_⟩
  · push_cast; exact mul_le_of_le_one_left (by positivity) (by linarith)
  · grw [one_sub_binTail_hoeffding (by linarith) p1 (half_pos hε).le (by linarith), h]

variable [Sheaves L] {C : Constants L} {A : α → L.Sub Unit} (σ : Sections C A) {B B' : L.Sub Unit} {k : ℕ} {S T : Set Site} {g : Perm Site}

/-- `C.regular A ⊓ (Bdl ⊓ On σ.sitesᶜ)`, as used in `Fibres.Off.dom`, `Fibres.sec_inf`. -/
def Off : Class L := C.regular A ⊓ (Bdl ⊓ On σ.sitesᶜ)

/-- `(σ.Γ k (sheaf B)).reindex (.prodPUnit _)`, as used in `Fibres.on_sec`, `Fibres.sec_top`. -/
def sec (k : ℕ) (B : L.Sub Unit) : L.Sub (Fin k) := (σ.Γ k (sheaf B)).reindex (.prodPUnit _)

theorem const_sec (k B) : C (sec σ k B) := Class.reindex _ (σ.const_Γ ..)
@[simp] theorem sec_top : sec σ k ⊤ = ⊤ := by simp [sec]
@[simp] theorem sec_bot : sec σ k ⊥ = ⊥ := by simp [sec]
theorem sec_perm (h : ∀ s ∈ σ.sites, g s = s) (k B) : sec σ k (perm g B) = perm g (sec σ k B) := by
  rw [sec, ← move_sheaf, σ.Γ_move _ _ h, sec, Lax.map_reindex]
theorem on_sec (h : On S B) : On (σ.sites ∪ S) (sec σ k B) := Class.reindex _ (σ.on_Γ (lies_sheaf h))

variable {σ}

theorem Off.dom {B : L.Sub ι} (h : Off σ B) : σ.Dom (sheaf B) := σ.dom_sheaf h.1 h.2.2
theorem Off.const {B : L.Sub ι} (h : C B) (o : On σ.sitesᶜ B) : Off σ B := ⟨C.regular_const h, C.bundle_of_constant h, o⟩
theorem Off.copy {B : L.Sub ι} (h : Off σ B) (e : ∀ s ∈ σ.sites, g s = s) : Off σ (perm g B) :=
  ⟨C.regular_perm g h.1, (subbundle_perm_iff g).2 h.2.1, by simpa only [Set.image_compl_eq g.bijective, Site.image_of_fix e] using On.image h.2.2 g⟩

theorem sec_inf (h : Off σ B) (h' : Off σ B') : sec σ k (B ⊓ B') = sec σ k B ⊓ sec σ k B' := by
  simp only [sec, sheaf_inf h.2.1 h'.2.1, σ.Γ_inf k (Off.dom h) (Off.dom h'), reindex_inf]

theorem sec_mono (h : Off σ B) (h' : Off σ B') (l : B ≤ B') : sec σ k B ≤ sec σ k B' := by
  rw [← inf_eq_left, ← sec_inf h h', inf_eq_left.2 l]

theorem sorted_sec_le {B : ℕ → L.Sub Unit} (h : ∀ i, Off σ (B i)) (j r) : sorted (fun i => sec σ k (B i)) j r ≤ sec σ k (sorted B j r) :=
  (sorted_rel (X := B) (fun a b => Off σ a ∧ b ≤ sec σ k a) (by simp) (by simp)
    (fun h h' => have s := Class.sup _ h.1 h'.1
      ⟨s, sup_le (h.2.trans (sec_mono h.1 s le_sup_left)) (h'.2.trans (sec_mono h'.1 s le_sup_right))⟩)
    (fun h h' => ⟨Class.inf _ h.1 h'.1, (inf_le_inf h.2 h'.2).trans (sec_inf h.1 h'.1).ge⟩) (fun i _ => ⟨h i, le_rfl⟩) r).2

theorem sec_pack_le {B : L.Sub ι} {Φ : L.Sub (ι ⊕ Unit)} (h : Off σ B) (p : IsPacking Φ) (m : C Φ) (o : On σ.sitesᶜ Φ) :
    sec σ k (pack Φ B) ≤ pack (packAlong (Fin k) Φ) (σ.Γ k (sheaf B)) := fun y hy => by
  have h' := (Off σ).pack (Off.const m o) h
  have l : (pack Φ B).comap .snd ⊓ Φ ≤ B.comap .fst := fun z ⟨a, b⟩ => by
    simpa using (p.packs.mem_pack_iff (x := fun i => z (.inl i)) (y := fun i => z (.inr i)) (by convert! b; ext (_ | _) <;> rfl)).1
      (by simpa using Lin.Sub.mem_comap.1 a)
  replace l := sheaf_mono (Bdl.comap h.2.1) l
  rw [sheaf_inf (Bdl.comap h'.2.1) (C.bundle_of_constant m), sheaf_comap _ h'.2.1, sheaf_comap _ h.2.1] at l
  replace l := σ.Γ_mono (k := k) (Class.inf _ (Class.comap _ (Off.dom h')) (σ.dom_const m o)) (Class.comap _ (Off.dom h)) l
  rw [σ.Γ_inf_const (Class.comap _ (Off.dom h')) m o, σ.Γ_comap _ _ (Off.dom h'), σ.Γ_comap _ _ (Off.dom h)] at l
  obtain ⟨z, hz⟩ := (p.along (Fin k)).target y
  refine mem_pack.2 ⟨z, ?_, hz⟩
  simpa using @l (fun q => Sum.elim (fun i => z (q.1, i)) (fun _ => y q.1) q.2)
    (by simpa using ⟨by simpa [sec] using hy, mem_packAlong.1 hz⟩)

variable {P : Class L} (x : PPoint C.toClass P F) {N : F.Sub (Fin k)}

theorem exc_sec_perm (o : On T B) (c : T.Countable) (d : Disjoint σ.sites T) (e : ∀ s ∈ σ.sites, g s = s) (n : On (T ∪ g '' T)ᶜ N) :
    exc (x (sec σ k (perm g B))) N = exc (x (sec σ k B)) N := by
  obtain ⟨S, l, c', n⟩ := On.exists_countable n
  have d' : Disjoint σ.sites (g '' T) := by rwa [← Site.image_of_fix e, Set.disjoint_image_iff g.injective]
  obtain ⟨h, f, f'⟩ := Site.exists_glue₂ (σ.countable.union c') c 1 g (by grind) (by rw [Perm.coe_one, Set.image_id]; grind)
  rw [← On.congr o f', sec_perm σ fun s m => f s (.inl m), x.map_perm _ (x.le (const_sec ..)), ← (perm h).excess_hom_eq (x _),
    On.fixed n fun s m => f s (.inr m)]

theorem sheaf_sorted_succ {B : ℕ → L.Sub Unit} (b : ∀ i, Bdl (B i)) (I : Pairwise fun i j => Indep (B i) (B j)) (j r) :
    sheaf (sorted B (j + 1) (r + 1)) = sheaf (sorted B j (r + 1)) ⊔ sheaf (sorted B j r ⊓ B j) := by
  have s r : Bdl (sorted B j r) := Class.sorted _ fun i _ => b i
  have i r : Indep (sorted B j r) (B j) := .sorted fun i h => I h.ne
  have t := Bdl.inf (s r) (b j)
  have e := ht_atLeast_insert (fun i _ => b i) notMem_range_self (b j) (fun i h => I (mem_range.1 h).ne) r
  simp only [← range_add_one, ← sorted_eq_atLeast (I.set_pairwise _)] at e
  have := sheaf_sat_eq_iff (F := sheaf (sorted B j (r + 1)) ⊔ sheaf (sorted B j r ⊓ B j))
  rw [Hom.map_sup, sat_sheaf (s _), sat_sheaf t, ← sorted_succ] at this
  rw [this, height_sheaf_sup (s _) t, ← inf_assoc, inf_eq_left.2 (sorted_antitone B j r.le_succ), (i _).ht_inf (s _) (b j),
    (i _).ht_inf (s _) (b j), e]
  linarith

theorem tendsto_sorted_sec {B : ℕ → L.Sub Unit} (h : ∀ i, Off σ (B i)) (I : Pairwise fun i j => Indep (B i) (B j)) (j r) :
    Tendsto (fun k => exc (sec σ k (sorted B j r)) (sorted (fun i => sec σ k (B i)) j r)) atTop (𝓝 0) := by
  have o j r : Off σ (sorted B j r) := Class.sorted _ fun i _ => h i
  induction j generalizing r with
  | zero => cases r <;> simp
  | succ j ih =>
    rcases r with _ | r; · simp
    have o' := Class.inf _ (o j r) (h j)
    have t := ((tendsto_H1 (bot_le (a := sheaf (sorted B j (r + 1)) ⊓ sheaf (sorted B j r ⊓ B j)))).comp tendsto_natCast_atTop_atTop).add
      ((ih (r + 1)).add (ih r))
    simp only [add_zero] at t
    refine squeeze_zero (by simp) (fun k => ?_) t
    refine (excess_triangle₄ _ (sec σ k (sorted B j (r + 1)) ⊔ sec σ k (sorted B j r ⊓ B j)) _).trans (add_le_add ?_ ?_)
    · simp only [sec, ← reindex_sup, excess_reindex, sheaf_sorted_succ (fun i => (h i).2.1) I]
      exact σ.excess_sections_sup_le (Off.dom (o ..)) (Off.dom o')
    · grw [sorted_succ, excess_sup_sup, sec_inf (o ..) (h j), excess_inf_right_le]

end GaussianFoundations.Fibres
