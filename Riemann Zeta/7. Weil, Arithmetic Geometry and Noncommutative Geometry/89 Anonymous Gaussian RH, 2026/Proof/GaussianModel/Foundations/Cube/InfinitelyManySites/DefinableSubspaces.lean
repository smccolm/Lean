-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Cube.Height.Main
import GaussianModel.Foundations.Cube.InfinitelyManySites.DegreeLimits

noncomputable section
namespace GaussianFoundations.Cube
open Matrix Lin.Sub

variable {R J P : Type} [Ring R] [Fintype P] {ι κ : Type} [Fintype ι] [Fintype κ]
  {L : Lin} [Module R L.M] [Acts R L] {c : J → L.Sub Unit} {X Y : L.Sub ι}

theorem IsDefinableSubspace.map (d : IsDefinableSubspace R c X) (f : Mat ι κ) : IsDefinableSubspace R c (X.map f) := by simpa using d.image (ofMat R f)
theorem IsDefinableSubspace.ker' (d : IsDefinableSubspace R c X) (f : Mat ι κ) : IsDefinableSubspace R c (X ⊓ .ker f) := by
  simpa [kernel] using d.ker (ofMat R f)
theorem IsDefinableSubspace.inf (d : IsDefinableSubspace R c X) (d' : IsDefinableSubspace R c Y) : IsDefinableSubspace R c (X ⊓ Y) := by
  rw [inf_eq_ker]; exact ((d.prod d').ker' _).map _

variable [Ranked L]

theorem IsLength.lipschitz {O ℓ} (h : IsLength O (ranks R c) ℓ) {a : ι → ℝ} {e : ℝ}
    (l : ∀ i, a i ≤ e ∧ -a i ≤ e) (d : IsDefinableSubspace R c X) (d' : IsDefinableSubspace R c Y) :
    dist (delta ℓ c a X) (delta ℓ c a Y) ≤ e * dist X Y := by
  have key {X Y : L.Sub ι} (d : IsDefinableSubspace R c X) (d' : IsDefinableSubspace R c Y) (le : X ≤ Y) :
      dist (delta ℓ c a X) (delta ℓ c a Y) ≤ e * (rk Y - rk X) := by
    have mono {a a'} (l : a ≤ a') : delta ℓ c a' X - delta ℓ c a X ≤ delta ℓ c a' Y - delta ℓ c a Y := by
      rw [h.delta_sub d l, h.delta_sub d' l]; exact ENNReal.toReal_mono (h.ne_top d' (dom_one_dg _)) (gauge_mono le _ _)
    have const {X : L.Sub ι} (d : IsDefinableSubspace R c X) e : delta ℓ c (fun _ => e) X = e * rk X := by
      simpa [delta] using h.delta_add d 0 e
    have h1 := mono (a := a) (a' := fun _ => e) fun i => (l i).1
    have h2 := mono (a := fun _ => -e) (a' := a) fun i => neg_le.1 (l i).2
    rw [const d, const d'] at h1 h2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine (dist_triangle_left _ _ _).trans ((add_le_add (key (d.inf d') d inf_le_left)
    (key (d.inf d') d' inf_le_right)).trans_eq ?_)
  rw [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm Y, mul_add]

theorem Lengths.exists_pre {O : Option P → Subring (RealShiftAlgebra R)} (Λ : Lengths O (ranks R c)) (top : ⊤ ∈ Set.range c)
    {𝒟 : Divisors} (t : P → 𝒟.group →ₗ[ℝ] ℝ) (ht : ∀ p D E, t p (D ⊓ E) = min (t p D) (t p E)) :
    ∃ p : PreDegrees 𝒟 L, (∀ D, p.degree D = ∑ q, t q D) ∧ (∀ j, p.Def (c j) ∧ p.ht (c j) = 0) ∧
      ∀ r : R, ∃ G : L.Sub (Unit ⊕ Unit), (∀ x, x ∈ G ↔ r • x (.inl ()) = x (.inr ())) ∧ p.Def G ∧
        ∀ D, (∀ q, AddMonoidAlgebra.single (t q D) r ∈ O (some q)) →
          p.ht G ≤ p.vol (Sum.elim (fun _ => 0) fun _ => D) G := by
  classical
  obtain ⟨H, pos, zero, exact⟩ := Λ.exists_height
  obtain ⟨h, eh⟩ : ∃ h : ∀ (ι : Type) [Finite ι], L.Sub ι → ℝ,
      ∀ {ι : Type} [Fintype ι] {X : L.Sub ι} (d : IsDefinableSubspace R c X), h ι X = H d.cls :=
    ⟨fun ι _ X => let _ := Fintype.ofFinite ι; if d : IsDefinableSubspace R c X then H d.cls else 0, fun {ι} i X d => by
      have (j : Fintype ι) : (if d : IsDefinableSubspace R c X then H d.cls else 0) = H (@IsDefinableSubspace.cls _ _ _ _ i _ _ _ _ _ d) := by
        obtain rfl := Subsingleton.elim i j; exact dite_eq_left d
      exact this _⟩
  obtain ⟨V, eV⟩ : ∃ V : ∀ (ι : Type) [Finite ι], (ι → 𝒟.group) → L.Sub ι → ℝ,
      ∀ {ι : Type} [Fintype ι] D (X : L.Sub ι), V ι D X = Λ.vol (fun p i => t p (D i)) X :=
    ⟨fun ι _ D X => let _ := Fintype.ofFinite ι; Λ.vol (fun p i => t p (D i)) X, fun _ _ => by dsimp only; congr!⟩
  have top (ι : Type) [Fintype ι] : IsDefinableSubspace R c (⊤ : L.Sub ι) ∧ h ι ⊤ = 0 := by
    obtain ⟨j, e⟩ := top
    rw [show (⊤ : L.Sub ι) = const fun _ => c j by ext; simp [e]]
    exact ⟨.const _, (eh (.const _)).trans (zero ..)⟩
  have mono p {D E} (l : D ≤ E) : t p D ≤ t p E := by rw [← inf_eq_left.2 l, ht]; exact min_le_right ..
  have pos {ι : Type} [Fintype ι] {X : L.Sub ι} (d : IsDefinableSubspace R c X) : 0 ≤ h ι X := eh d ▸ pos _
  have exact {ι κ : Type} [Fintype ι] [Fintype κ] {X : L.Sub ι} (d : IsDefinableSubspace R c X) (f : Matrix κ ι R) D E hf :=
    exact ι κ X d f D E hf
  simp only [← eh] at exact
  have exact' {ι κ : Type} [Fintype ι] [Fintype κ] {X : L.Sub ι} (d : IsDefinableSubspace R c X) (f : Mat ι κ)
      (D : P → ι → ℝ) (E : P → κ → ℝ) (hf : ∀ p, f.Integral (D p) (E p)) := exact d (ofMat R f) D E fun p k i => by
    by_cases l : D p i ≤ E p k
    · simpa [ofMat, sh, AddMonoidAlgebra.intCast_def] using
        mul_mem ((Λ.isLength (some p)).sh_mem _ (sub_nonneg.2 l)) (intCast_mem _ (f.row k i))
    have := hf p k (Pi.single i 1) fun j hj => Pi.single_eq_of_ne (by grind) _
    rw [← act_ofMat (R := ℤ)] at this
    simp [ofMat, show f.row k i = 0 by simpa [act_apply, Pi.single_apply, ofMat] using this]
  simp only [kernel, image_ofMat, preimage_ofMat] at exact'
  have bot (ι : Type) [Fintype ι] : IsDefinableSubspace R c (⊥ : L.Sub ι) := by simpa [Lin.Sub.ker] using (top ι).1.ker' (1 : Mat ι ι)
  have vbot {ι : Type} [Fintype ι] D : Λ.vol D (⊥ : L.Sub ι) = 0 := Finset.sum_eq_zero fun p _ => by
    have := (Λ.isLength (some p)).isOrder
    have z (m n : Rows R ι) (d : Dom 1 n) : ell (Λ.ℓ (some p)) c ⊥ m n = 0 := by
      obtain ⟨e, l, he⟩ := ((((dom_one m).trans d).eventually (O (some p))).and (Filter.eventually_ge_atTop 0)).exists
      have := ((Λ.isLength (some p)).isGauge ⊥).mono l (RowsInSpan.rfl (m := n))
      rw [(Λ.isLength _).rank_full (bot ι) d he] at this
      simp only [rk_bot, mul_zero, ENNReal.ofReal_zero, le_zero_iff] at this; simp [ell, this]
    simp [delta, z, dom_one_dg]
  have vtop (a : P → ℝ) : Λ.vol (fun p _ => a p) (⊤ : L.Sub Unit) = ∑ p, a p := Finset.sum_congr rfl fun p _ => by
    simpa [delta] using (Λ.isLength (some p)).delta_add (top Unit).1 0 (a p)
  refine ⟨{
    degree D := ∑ q, t q D
    Def := ⟨fun {ι} _ X => let _ := Fintype.ofFinite ι; IsDefinableSubspace R c X, fun {ι} _ => (@top ι (.ofFinite ι)).1,
      fun {ι} _ _ _ d d' => let _ := Fintype.ofFinite ι; IsDefinableSubspace.inf d d',
      fun {ι κ} _ _ f _ d => let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ; IsDefinableSubspace.map d f,
      fun {ι κ} _ _ f _ d => let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
        by rw [comap_eq_ker]; exact (((top ι).1.prod d).ker' _).map _⟩
    ht := h _
    vol := V _
    ht_nonneg {ι} _ _ d := let _ := Fintype.ofFinite ι; pos d
    ht_top {ι} _ := (@top ι (.ofFinite ι)).2
    ht_prod {ι κ} _ _ X Y d d' := ?_
    lipschitz {ι} _ D E X Y l hE d d' := ?_
    vol_bot {ι} _ D := let _ := Fintype.ofFinite ι; (eV ..).trans (vbot _)
    vol_zero {ι} _ X := let _ := Fintype.ofFinite ι; (eV ..).trans (by simp [vol, delta, ← Pi.zero_def])
    vol_add {ι} _ D E X d := ?_
    vol_prod {ι κ} _ _ D E X Y d d' := ?_
    vol_diagonal D E := ?_
    exact {ι κ} _ _ f D E X hf d := ?_ }, fun _ => rfl, fun j => ?_, fun r => ?_⟩
  all_goals try let _ := Fintype.ofFinite ι
  all_goals try let _ := Fintype.ofFinite κ
  · rw [eh (IsDefinableSubspace.prod d d'), eh d, eh d']; exact map_add H (IsDefinableSubspace.cls d) (IsDefinableSubspace.cls d')
  · rw [eV, eV, Finset.sum_mul]
    exact dist_sum_sum_le_of_le _ fun p _ => (Λ.isLength _).lipschitz
      (fun i => ⟨mono p (l i).1, by simpa using mono p (l i).2⟩) d d'
  · rw [eV, eV]; simp [vol, (Λ.isLength _).delta_add d, Finset.sum_add_distrib, Finset.mul_sum, mul_comm]
  · rw [eV, eV, eV, vol, vol, vol, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [← (Λ.isLength _).delta_prod d d']; congr 1; ext (i | i) <;> rfl
  · have d : IsDefinableSubspace R c (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) := by simpa using (top _).1.ker' _
    have e : (⊤ : L.Sub Unit).map (.pair 1 1 : Mat Unit (Unit ⊕ Unit)) = ker (.fst - .snd) := by
      ext x; exact ⟨by rintro ⟨y, -, rfl⟩; simp, fun h =>
        ⟨fun _ => x (.inl ()), trivial, by simpa [funext_iff, sub_eq_zero] using h⟩⟩
    have low (a b : P → ℝ) := exact' (top Unit).1 (.pair 1 1 : Mat Unit (Unit ⊕ Unit)) (fun p _ => min (a p) (b p))
      (fun p => Sum.elim (fun _ => a p) fun _ => b p) (by simp +contextual [Mat.Integral])
    rw [e, show ⊤ ⊓ ker (.pair 1 1 : Mat Unit (Unit ⊕ Unit)) = (⊥ : L.Sub Unit) by ext; simp [funext_iff]] at low
    simp only [vbot, vtop, (top _).2] at low
    have z := low 0 0
    simp [vol, delta, ← Pi.zero_def] at z
    have up p (a : Unit ⊕ Unit → ℝ) i : delta (Λ.ℓ (some p)) c a (ker (.fst - .snd)) ≤ a i := by
      have := exact' d (.pull fun _ : Unit => i) (fun q => if q = p then a else 0) (fun q _ => if q = p then a i else 0)
        fun q k x h => by simpa using h i (by split <;> simp)
      rw [show ker (.fst - .snd) ⊓ ker _ = (⊥ : L.Sub (Unit ⊕ Unit)) by
          ext; cases i <;> simp [funext_iff, sub_eq_zero] <;> grind,
        show (ker (.fst - .snd)).map _ = (⊤ : L.Sub Unit) from
          top_unique fun x _ => ⟨fun _ => x (), by simp, by simp⟩, vbot, vtop, (top _).2, vol,
        Finset.sum_eq_single p (by simp +contextual [delta]) (by simp)] at this
      simp at this; linarith [pos (bot Unit), pos (bot (Unit ⊕ Unit))]
    rw [eV]; simp only [ht]
    refine le_antisymm (Finset.sum_le_sum fun p _ => le_min (up p _ (.inl ())) (up p _ (.inr ()))) ?_
    rw [show (fun p i => t p (Sum.elim (fun _ => D) (fun _ => E) i)) =
      fun p => Sum.elim (fun _ : Unit => t p D) fun _ : Unit => t p E by ext p (i | i) <;> rfl]
    linarith [low (t · D) (t · E), pos d, pos (bot Unit)]
  · simpa only [eV] using exact' d f (fun p i => t p (D i)) (fun p k => t p (E k))
      fun p k x h => hf k x fun i l => h i (mono p l)
  · change IsDefinableSubspace R c (c j) ∧ h _ _ = 0
    rw [show c j = const fun _ => c j by ext; simp [Unique.forall_iff]]
    exact ⟨.const _, (eh (.const _)).trans (zero ..)⟩
  · let f : Matrix (Unit ⊕ Unit) Unit R := .of fun i _ => Sum.elim (fun _ => 1) (fun _ => r) i
    refine ⟨image f ⊤, fun x => ⟨by rintro ⟨y, -, rfl⟩; simp [f, act_apply], fun h =>
      ⟨fun _ => x (.inl ()), trivial, by simp [funext_iff, act_apply, f, h]⟩⟩, (top _).1.image f, fun D hD => ?_⟩
    have := exact (top _).1 f (fun _ _ => 0) (fun p i => t p (Sum.elim (fun _ => 0) (fun _ => D) i))
      (by simp [f, hD, ← AddMonoidAlgebra.one_def])
    rw [show ⊤ ⊓ kernel f = (⊥ : L.Sub Unit) by ext; simp +contextual [funext_iff, act_apply, f, Unique.forall_iff],
      vbot, vtop, (top _).2, ← eV] at this
    simp only [Finset.sum_const_zero] at this ⊢; linarith [pos (bot Unit)]

end GaussianFoundations.Cube
