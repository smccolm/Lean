-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Defs.TensorSubobjectAxioms

noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology
variable {L : Lin} {ι κ μ α : Type}

namespace Mat.Integral
variable {T : Type} [Preorder T] {D D' : ι → T} {E E' : κ → T} {F : μ → T} {f f' : Mat ι κ}

theorem of_le (f : Mat ι κ) (h : ∀ i k, D i ≤ E k) : f.Integral D E := fun k x hx => by
  rw [show x = 0 from funext fun i => hx i (h i k), map_zero]; rfl
theorem const (f : Mat ι κ) (V : T) : f.Integral (fun _ => V) fun _ => V := of_le f fun _ _ => le_rfl
theorem pull {e : κ → ι} (h : ∀ k, D (e k) ≤ E k) : (Mat.pull e).Integral D E := fun k x hx => by simpa using hx _ (h k)
theorem one (h : ∀ i, D i ≤ D' i) : (1 : Mat ι ι).Integral D D' := pull h
theorem refl (D : ι → T) : (1 : Mat ι ι).Integral D D := one fun _ => le_rfl
theorem fst : Mat.fst.Integral (Sum.elim D E) D := pull fun _ => le_rfl
theorem snd : Mat.snd.Integral (Sum.elim D E) E := pull fun _ => le_rfl
theorem zero : (0 : Mat ι κ).Integral D E := fun _ _ _ => by simp
theorem add (h : f.Integral D E) (h' : f'.Integral D E) : (f + f').Integral D E := fun k x hx => by simp [h k x hx, h' k x hx]
theorem sub (h : f.Integral D E) (h' : f'.Integral D E) : (f - f').Integral D E := fun k x hx => by simp [h k x hx, h' k x hx]
theorem neg (h : f.Integral D E) : (-f).Integral D E := fun k x hx => by simp [h k x hx]
theorem comp {g : Mat κ μ} (hg : g.Integral E F) (h : f.Integral D E) : (g.comp f).Integral D F := fun m x hx => by
  rw [comp_app]; exact hg m _ fun k hk => h k x fun i hi => hx i (hi.trans hk)
theorem pair {g : Mat ι μ} (h : f.Integral D E) (hg : g.Integral D F) : (f.pair g).Integral D (Sum.elim E F) := by
  rintro (k | k) x hx; exacts [h k x hx, hg k x hx]
theorem mono (h : f.Integral D E) (hD : ∀ i, D' i ≤ D i) (hE : ∀ k, E k ≤ E' k) : f.Integral D' E' :=
  fun k x hx => h k x fun i hi => hx i ((hD i).trans (hi.trans (hE k)))
theorem extend {e : ι → κ} (h : ∀ i, D i ≤ E (e i)) : (Mat.extend e).Integral D E := fun k x hx => by
  classical
  rw [extend_app, Function.extend_def]; split
  next p => exact hx _ ((h _).trans (by rw [p.choose_spec]))
  · rfl

end Mat.Integral

variable [Finite ι] [Finite κ]

theorem sigma_sum {T : Type} (P : Class L) (F : ∀ {ι : Type} [Finite ι], (ι → T) → L.Sub ι → ℝ)
    (bot : ∀ {ι : Type} [Finite ι] (D : ι → T), F D ⊥ = 0)
    (reindex : ∀ {ι κ : Type} [Finite ι] [Finite κ] (e : ι ≃ κ) D X, P X → F D (X.reindex e) = F (fun i => D (e i)) X)
    (prod : ∀ {ι κ : Type} [Finite ι] [Finite κ] D E (X : L.Sub ι) (Y : L.Sub κ), P X → P Y → F (Sum.elim D E) (X.prod Y) = F D X + F E Y)
    [Fintype α] {ι : α → Type} [∀ a, Finite (ι a)] (D) (X : ∀ a, L.Sub (ι a)) (hX : ∀ a, P (X a)) :
    F D (sigma X) = ∑ a, F (fun i => D ⟨a, i⟩) (X a) := by
  revert ι
  refine Fintype.induction_empty_option (P := fun α _ => ∀ {ι : α → Type} [∀ a, Finite (ι a)] (D) (X : ∀ a, L.Sub (ι a)), (∀ a, P (X a)) →
    F D (sigma X) = ∑ a, F (fun i => D ⟨a, i⟩) (X a)) (fun α β _ e h ι _ D X hX => ?_) (fun D X _ => ?_) (fun α _ h ι _ D X hX => ?_) α
  · let _ := Fintype.ofEquiv β e.symm
    rw [← e.sum_comp]
    refine .trans ?_ (h (fun p => D (e.sigmaCongrLeft p)) (fun a => X (e a)) fun _ => hX _)
    rw [← reindex _ _ _ (P.sigma fun _ => hX _)]; congr 1; ext
    simpa using e.surjective.forall
  · rw [show sigma X = ⊥ by ext; simp [funext_iff], bot]; simp
  · let e : ι none ⊕ (Σ a, ι (some a)) ≃ Σ a, ι a :=
      ⟨Sum.elim (⟨none, ·⟩) fun x => ⟨_, x.2⟩, fun | ⟨none, x⟩ => .inl x | ⟨some a, x⟩ => .inr ⟨a, x⟩,
        by rintro (_ | _) <;> rfl, by rintro ⟨_ | _, _⟩ <;> rfl⟩
    have p := P.sigma fun a => hX (some a)
    rw [Fintype.sum_option, ← h (fun p => D ⟨some p.1, p.2⟩) _ fun _ => hX _, ← prod _ _ _ _ (hX _) p,
      show sigma X = ((X none).prod (sigma fun a => X (some a))).reindex e by ext; simp [Option.forall, e], reindex _ _ _ (P.prod (hX _) p)]
    congr 1; ext (i | i) <;> rfl

variable [Ranked L] [Degrees L] {X Y : L.Sub ι}

export Degrees (ht_nonneg ht_top ht_prod continuous_vol vol_zero vol_prod)
attribute [simp] ht_top vol_zero
attribute [fun_prop] continuous_vol

theorem ht_exact (f : Mat ι κ) (h : Bdl X) : ht (X ⊓ ker f) + ht (X.map f) ≤ ht X := by
  have := Degrees.exact (.const f 0) h
  rw [vol_zero, vol_zero, vol_zero] at this; linarith

theorem ht_map_le (f : Mat ι κ) (h : Bdl X) : ht (X.map f) ≤ ht X := by
  linarith [ht_exact f h, ht_nonneg (X := X ⊓ ker f) (by in_class)]

@[simp] theorem ht_bot : ht (⊥ : L.Sub ι) = 0 := by
  refine le_antisymm ?_ (ht_nonneg Bdl.bot)
  rw [show (⊥ : L.Sub ι) = map (0 : Mat ι ι) ⊤ by ext; simp [eq_comm]]
  exact (ht_map_le _ Bdl.top).trans ht_top.le

theorem ht_map_eq {f : Mat ι κ} (g : Mat κ ι) (h : Bdl X) (e : ∀ x ∈ X, g.app (f.app x) = x) : ht (X.map f) = ht X := by
  refine le_antisymm (ht_map_le f h) (le_of_eq_of_le ?_ (ht_map_le g (Bdl.map h)))
  congr 1; ext x; simp only [Lin.Sub.mem_map]; grind

theorem ht_reindex (e : ι ≃ κ) (h : Bdl X) : ht (X.reindex e) = ht X := by
  rw [reindex_eq_map]; exact ht_map_eq (.pull e) h (by simp)

omit [Ranked L] [Degrees L] in
theorem Lin.Sub.map_fst_fibre (f : Mat ι κ) (X : L.Sub ι) (Z : L.Sub κ) :
    (X.prod Z ⊓ ker (f.comp .fst + .snd)).map .fst = X ⊓ Z.comap f := by
  refine le_antisymm (map_le_iff.2 fun x ⟨h, e⟩ => ⟨h.1, ?_⟩) fun x h => ⟨Sum.elim x (-f.app x), ?_, by simp⟩
  · have : f.app (Mat.fst.app x) + Mat.snd.app x = 0 := by simpa using e
    exact mem_comap.2 (eq_neg_of_add_eq_zero_left this ▸ neg_mem (s := Z) h.2)
  · simpa [funext_iff] using ⟨h.1, neg_mem (s := Z) h.2⟩

omit [Ranked L] [Degrees L] in
theorem Lin.Sub.map_fibre (f : Mat ι κ) (X : L.Sub ι) (Z : L.Sub κ) : (X.prod Z).map (f.comp .fst + .snd) = X.map f ⊔ Z := by
  ext z; simp only [mem_sup, mem_map, Mat.add_app, Mat.comp_app]
  exact ⟨fun ⟨x, h, e⟩ => ⟨_, ⟨_, h.1, rfl⟩, _, h.2, e⟩, by
    rintro ⟨_, ⟨x, h, rfl⟩, y, h', rfl⟩; exact ⟨Sum.elim x y, by simp [h, h']⟩⟩

theorem ht_fibre (f : Mat ι κ) {Z : L.Sub κ} (h : Bdl X) (hZ : Bdl Z) : ht (X ⊓ Z.comap f) + ht (X.map f ⊔ Z) ≤ ht X + ht Z := by
  rw [← ht_prod h hZ, ← map_fibre, ← map_fst_fibre]
  exact (add_le_add (ht_map_le _ (by in_class)) le_rfl).trans (ht_exact _ (Bdl.prod h hZ))

theorem ht_sup_add_inf (h : Bdl X) (h' : Bdl Y) : ht (X ⊔ Y) + ht (X ⊓ Y) ≤ ht X + ht Y := by
  simpa [add_comm] using ht_fibre 1 h h'
theorem ht_sup_le (h : Bdl X) (h' : Bdl Y) : ht (X ⊔ Y) ≤ ht X + ht Y := by linarith [ht_sup_add_inf h h', ht_nonneg (Bdl.inf h h')]
theorem ht_inf_le (h : Bdl X) (h' : Bdl Y) : ht (X ⊓ Y) ≤ ht X + ht Y := by linarith [ht_sup_add_inf h h', ht_nonneg (Bdl.sup h h')]

theorem ht_comap_le (f : Mat κ ι) (h : Bdl X) : ht (X.comap f) ≤ ht X := by
  have := ht_fibre f Bdl.top h
  rw [top_inf_eq, ht_top] at this; linarith [ht_nonneg (X := map f ⊤ ⊔ X) (by in_class)]

theorem ht_comap_eq {f : Mat κ ι} (h : Bdl X) (e : X ≤ map f ⊤) : ht (X.comap f) = ht X := by
  refine le_antisymm (ht_comap_le f h) (le_of_eq_of_le ?_ (ht_map_le f (Bdl.comap h)))
  rw [← top_inf_eq (X.comap f), map_inf_comap, inf_eq_right.2 e]

theorem ht_finsetInf_le {β : Type*} {s : Finset β} {X : β → L.Sub ι} (h : ∀ a ∈ s, Bdl (X a)) : ht (s.inf X) ≤ ∑ a ∈ s, ht (X a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.inf_cons, Finset.sum_cons]; linarith [ht_inf_le h.1 (Bdl.finsetInf h.2), ih h.2]

theorem ht_finsetSup_le {β : Type*} {s : Finset β} {X : β → L.Sub ι} (h : ∀ a ∈ s, Bdl (X a)) : ht (s.sup X) ≤ ∑ a ∈ s, ht (X a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.sup_cons, Finset.sum_cons]; linarith [ht_sup_le h.1 (Bdl.finsetSup h.2), ih h.2]

theorem ht_inter_le [Fintype α] {X : α → L.Sub ι} (h : ∀ a, Bdl (X a)) : ht (inter X) ≤ ∑ a, ht (X a) := by
  rw [show inter X = Finset.univ.inf X by ext; simp]; exact ht_finsetInf_le fun a _ => h a

theorem ht_sigma [Fintype α] {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a, L.Sub (ι a)} (h : ∀ a, Bdl (X a)) :
    ht (sigma X) = ∑ a, ht (X a) :=
  sigma_sum Bdl (fun _ X => ht X) (by simp) (fun e _ _ => ht_reindex e) (fun _ _ _ _ => ht_prod) (fun _ => ()) X h

theorem ht_pi [Fintype α] {X : α → L.Sub ι} (h : ∀ a, Bdl (X a)) : ht (pi X) = ∑ a, ht (X a) := by
  rw [← ht_sigma h, ← ht_reindex (Equiv.sigmaEquivProd α ι) (Bdl.sigma h)]; congr 1; ext; simp

theorem ht_right (h : Bdl X) : ht (X.right κ) = Nat.card κ * ht X := by
  have := Fintype.ofFinite κ; simp [right, ht_pi fun _ : κ => h]

theorem ht_left (h : Bdl X) : ht (X.left κ) = Nat.card κ * ht X := by
  rw [← ht_right h, ← ht_reindex (Equiv.prodComm κ ι) (Bdl.right h)]; congr 1; ext; simp

theorem ht_pow {Q : L.Sub Unit} (h : Bdl Q) : ht (Q.pow ι) = Nat.card ι * ht Q := by
  rw [← ht_right h, ← ht_reindex (Equiv.prodPUnit ι) (Bdl.right h)]; congr 1; ext; simp

theorem bdl_and_height_le_of_tendsto {β : Type*} {l : Filter β} {Z : β → L.Sub ι} {c : β → ℝ} {a : ℝ} (hZ : Tendsto Z l (𝓝 X))
    (hc : Tendsto c l (𝓝 a)) (h : ∃ᶠ n in l, Bdl (Z n) ∧ ht (Z n) ≤ c n) : Bdl X ∧ ht X ≤ a := by
  have H b (hb : a < b) : Bdl X ∧ ht X ≤ b := (Degrees.closed b).mem_of_frequently_of_tendsto
    ((h.and_eventually (hc.eventually_le_const hb)).mono fun n h => ⟨h.1.1, h.1.2.trans h.2⟩) hZ
  exact ⟨(H _ (lt_add_one a)).1, le_of_forall_gt_imp_ge_of_dense fun b hb => (H b hb).2⟩

theorem bdl_and_height_le_of_approximation {a : ℝ} (h : ∀ ε > 0, ∃ Y, Bdl Y ∧ dist Y X ≤ ε ∧ ht Y ≤ a + ε) : Bdl X ∧ ht X ≤ a := by
  choose Z hZ using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact bdl_and_height_le_of_tendsto (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (hZ n).2.1) t))
    (by simpa only [add_zero] using t.const_add a) (.of_forall fun n => ⟨(hZ n).1, (hZ n).2.2⟩)

/-- Construction for height used in `neutral_iff`, `Neutral.bdl`. -/
def Neutral : Class L where
  Mem X := Bdl X ∧ ht X = 0
  top := by simp
  inf h h' := ⟨Bdl.inf h.1 h'.1, by linarith [ht_inf_le h.1 h'.1, ht_nonneg (Bdl.inf h.1 h'.1), h.2, h'.2]⟩
  map h := ⟨Bdl.map h.1, ((ht_map_le _ h.1).trans h.2.le).antisymm (ht_nonneg (Bdl.map h.1))⟩
  comap h := ⟨Bdl.comap h.1, ((ht_comap_le _ h.1).trans h.2.le).antisymm (ht_nonneg (Bdl.comap h.1))⟩

theorem neutral_iff : Neutral X ↔ Bdl X ∧ ht X = 0 := .rfl
theorem neutral_iff_le : Neutral X ↔ Bdl X ∧ ht X ≤ 0 := and_congr_right fun h => ⟨le_of_eq, fun l => l.antisymm (ht_nonneg h)⟩
theorem Neutral.bdl (h : Neutral X) : Bdl X := h.1
theorem Neutral.ht_eq (h : Neutral X) : ht X = 0 := h.2
theorem neutral_class_le_bdl : (Neutral : Class L) ≤ Bdl := fun _ _ _ h => h.1
theorem closed_neutral : (Neutral : Class L).Closed := fun ι _ => by simpa only [neutral_iff_le] using Degrees.closed (L := L) (ι := ι) 0

theorem ht_inf_neutral (h : Bdl X) (h' : Neutral Y) : ht (X ⊓ Y) ≤ ht X := by simpa [h'.2] using ht_inf_le h h'.1
theorem ht_sup_neutral (h : Bdl X) (h' : Neutral Y) : ht (X ⊔ Y) ≤ ht X := by simpa [h'.2] using ht_sup_le h h'.1

theorem ht_map_of_injOn {f : Mat ι κ} (h : Bdl X) (hY : Neutral Y) (le : X ≤ Y) (inj : Y ⊓ ker f = ⊥) : ht (X.map f) = ht X := by
  refine le_antisymm (ht_map_le f h) (le_trans ?_ (ht_comap_le f (Bdl.map h)))
  refine le_of_eq_of_le ?_ (ht_inf_neutral (by in_class) hY)
  rw [Lin.Sub.comap_map, sup_inf_assoc_of_le _ le, inf_comm, inj, sup_bot_eq]

section
variable {L : Lin} [Sited L] [Degrees L] [Invariant L] {X : L.Sub ι} (g : Equiv.Perm Site)

export Invariant (ht_perm vol_perm)
attribute [simp] vol_perm

@[simp] theorem subbundle_perm_iff : Bdl (perm g X) ↔ Bdl X :=
  ⟨fun h => by simpa [← perm_mul] using Invariant.bdl_perm g⁻¹ h, Invariant.bdl_perm g⟩

@[simp] theorem neutral_perm : Neutral (perm g X) ↔ Neutral X := by
  simp +contextual [neutral_iff, ht_perm]

end
end GaussianFoundations
