-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Orders.Products

noncomputable section
namespace GaussianFoundations.Places.Proof
open Lin.Sub Sheaf MeasureTheory Set Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι : Type} [Finite ι] {F G : L.Sheaf ι} {I A B : ℕ → L.Sheaf Unit} {X Y O P R : L.Sheaf Unit} {m : ℕ}

/-- Construction for words and quantiles used in `Places.Proof.wordSum_le`, `Places.Proof.wordSum_sup`. -/
def wordSum (I : ℕ → L.Sheaf Unit) : ℕ → (ℕ → L.Sheaf Unit) → L.Sheaf Unit
  | 0, A => A 0
  | m + 1, A => wordSum I m A ⊔ wordSum I m (fun k => A (k + 1)) * I m

/-- Construction for words and quantiles used in `Places.Proof.wordMin_min`, `Places.Proof.wordMin_const`. -/
def wordMin : ∀ m, (ℕ → ℝ≥0∞) → (Fin m → ℝ≥0∞) → ℝ≥0∞
  | 0, J, _ => J 0
  | m + 1, J, e => min (wordMin m J (Fin.init e)) (wordMin m (fun k => J (k + 1)) (Fin.init e) + e (.last m))

theorem wordMin_min (J K : ℕ → ℝ≥0∞) (b e) : wordMin m (fun k => min (J k) (K k + b)) e = min (wordMin m J e) (wordMin m K e + b) := by
  induction m generalizing J K with
  | zero => rfl
  | succ m ih => simp only [wordMin, ih, min_add]; ac_rfl

theorem wordMin_const (b e) : wordMin m (fun _ => b) e = b := by induction m <;> simp [wordMin, *]

theorem wordMin_single (k e) : wordMin m (fun j => if j = k then 0 else ∞) e = wordOrder k e := by
  induction m generalizing k with
  | zero => cases k <;> simp [wordMin, wordOrder_eq_top]
  | succ m ih => cases k <;> simp [wordMin, wordOrder_succ, ih]

theorem measurable_wordMin {α : Type*} [MeasurableSpace α] {J : α → ℕ → ℝ≥0∞} {e : α → Fin m → ℝ≥0∞} (h : ∀ k, Measurable (J · k))
    (k : ∀ i, Measurable (e · i)) : Measurable fun a => wordMin m (J a) (e a) := by
  induction m generalizing J with
  | zero => exact h 0
  | succ m ih => exact (ih h fun _ => k _).min ((ih (fun _ => h _) fun _ => k _).add (k _))

theorem apart_wordSum (h : ∀ i < m, Sheaf.Apart (I i) F) (k : ∀ j, Sheaf.Apart (A j) F) : Sheaf.Apart (wordSum I m A) F := by
  induction m generalizing A with
  | zero => exact k 0
  | succ m ih => rw [Nat.forall_lt_succ_right] at h; exact (ih h.1 k).sup_left ((ih h.1 fun _ => k _).mul_left h.2)

theorem wordSum_sup (s : Separate I m) (a : ∀ i < m, ∀ k, Sheaf.Apart (A k) (I i)) (b : ∀ i < m, ∀ k, Sheaf.Apart (B k) (I i)) :
    wordSum I m (fun k => A k ⊔ B k) = wordSum I m A ⊔ wordSum I m B := by
  induction m generalizing A B with
  | zero => rfl
  | succ m ih =>
    rw [Nat.forall_lt_succ_right] at a b
    rw [wordSum, ih s.init a.1 b.1, ih s.init (fun i h _ => a.1 i h _) fun i h _ => b.1 i h _,
      (apart_wordSum s.last fun _ => a.2 _).sup_mul (apart_wordSum s.last fun _ => b.2 _), sup_sup_sup_comm]; rfl

theorem wordSum_mul (h : ∀ i < m, Sheaf.Apart (I i) X) (k : ∀ j, Sheaf.Apart (A j) X) : wordSum I m (fun j => A j * X) = wordSum I m A * X := by
  induction m generalizing A with
  | zero => rfl
  | succ m ih =>
    rw [Nat.forall_lt_succ_right] at h
    rw [wordSum, ih h.1 k, ih h.1 fun _ => k _, wordSum, (apart_wordSum h.1 k).sup_mul ((apart_wordSum h.1 fun _ => k _).mul_left h.2), mul_right_comm]

theorem wordSum_le (h : ∀ k, A k ≤ O) : A 0 ≤ wordSum I m A ∧ wordSum I m A ≤ O := by
  induction m generalizing A with
  | zero => exact ⟨le_rfl, h 0⟩
  | succ m ih => exact ⟨le_sup_of_le_left (ih h).1, sup_le (ih h).2 ((mul_le_inf ..).trans (inf_le_left.trans (ih fun _ => h _).2))⟩

theorem wordSum_const : wordSum I m (fun _ => O) = O := ge_antisymm_iff.2 (wordSum_le fun _ => le_rfl)
theorem isLat_wordSum (h : ∀ k, IsLat (A k) O) : IsLat (wordSum I m A) O := (wordSum_le fun k => (h k).le).elim (h 0).upper

theorem wordSum_single (k) : wordSum I m (fun j => if j = k then ⊤ else ⊥) = words I m k := by
  induction m generalizing k with
  | zero => cases k <;> simp [wordSum]
  | succ m ih => cases k <;> simp [wordSum, words_succ, ih]

/-- `∃ z : Lim (Lat L), z.seq = x ∧ ∃ h : Below z z, .mk h = J`, as used in `Places.Proof.Tends.sup`, `Places.Proof.Tends.add`. -/
def Tends (x : ℕ → Lat L) (J : IdealMonoid₂ (Lim (Lat L))) : Prop := ∃ z : Lim (Lat L), z.seq = x ∧ ∃ h : Below z z, .mk h = J

theorem mk_eq_mk {Λ : Type} [Lattices Λ] {x y : Λ} (h : Below x y) (k : Below y x) : IdealMonoid₂.mk (h.trans k) = .mk (k.trans h) :=
  Quotient.sound (s := (idealCon Λ).toSetoid) (And.intro h k)

theorem mk_eq_inf {Λ : Type} [Lattices Λ] {x y z : Lim Λ} (h : Below x x) (k : Below y y) (a : ∀ n q, col (z.seq n - q) ≤ col (x.seq n - q))
    (b : ∀ n q, col (z.seq n - q) ≤ col (y.seq n - q)) (c : ∀ n q, col (x.seq n ⊓ q) + col (y.seq n ⊓ q) ≤ col (z.seq n ⊓ q) + col q) :
    ∃ e : Below z z, IdealMonoid₂.mk e = .mk h ⊓ .mk k := by
  have a : Below z x := (le_of_tendsto_of_tendsto' (z - x).tendsto (x - x).tendsto fun n => a n _).trans h
  have b : Below z y := (le_of_tendsto_of_tendsto' (z - y).tendsto (y - y).tendsto fun n => b n _).trans k
  have c (q : Lim Λ) := le_of_tendsto_of_tendsto' ((x ⊓ q).tendsto.add (y ⊓ q).tendsto) ((z ⊓ q).tendsto.add q.tendsto) fun n => c n _
  have u : Below (x ⊓ y) z := below_iff.2 (by have := c (x ⊓ y); simp only [col_comm _ (x ⊓ y)] at this; linarith [(h.inf_left y).col_inf, (k.inf_right x).col_inf])
  exact ⟨(a.inf b).trans u, (mk_eq_mk (a.inf b) u).trans (IdealMonoid₂.mk_inf h k)⟩

theorem Tends.sup {O : ℕ → L.Sheaf Unit} {J K} (a : ∀ n, IsLat (A n) (O n)) (b : ∀ n, IsLat (B n) (O n)) :
    Tends (fun n => lat (A n) (O n)) J → Tends (fun n => lat (B n) (O n)) K → Tends (fun n => lat (A n ⊔ B n) (O n)) (J ⊓ K) := by
  rintro ⟨x, e, h, rfl⟩ ⟨y, e', k, rfl⟩
  have c n := (a n).sup (b n)
  obtain ⟨z, f⟩ : ∃ z : Lim (Lat L), z.seq = fun n => lat (A n ⊔ B n) (O n) := by
    refine ⟨x.ofLe (fun n => lat (A n ⊔ B n) (O n)) fun n => ?_, rfl⟩
    simp only [e, col_eq, (c n).col, (a n).col]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (height_anti le_sup_left ((c n).sat_eq.trans (a n).sat_eq.symm).le) _) (a n).pos.le
  refine ⟨z, f, mk_eq_inf h k (fun n q => ?_) (fun n q => ?_) fun n q => ?_⟩ <;> simp only [e, e', f]
  · exact (a n).col_sub_le (c n) le_sup_left le_rfl q
  · exact (b n).col_sub_le (c n) le_sup_right le_rfl q
  · refine le_trans ?_ (add_le_add_right (col_inf_le_right (lat (A n ⊓ B n) (O n)) q) _)
    simp only [col_eq, (a n).col_inf, (b n).col_inf, (c n).col_inf, ((a n).inf (b n)).col_inf, ← add_div]
    exact div_le_div_of_nonneg_right (cut_supermodular (a n).le (b n).le _) (rk_nonneg _)

theorem Tends.add {x y z : ℕ → Lat L} {J K} (e : ∀ n, x n + y n = z n) : Tends x J → Tends y K → Tends z (J + K) := by
  rintro ⟨x, rfl, h, rfl⟩ ⟨y, rfl, k, rfl⟩; exact ⟨x + y, funext e, h.add k, rfl⟩

theorem Tends.zero (h : ∀ n, IsLat (A n) (A n)) : Tends (fun n => lat (A n) (A n)) 0 :=
  let z : Lim (Lat L) := ⟨fun n => lat (A n) (A n), 0, by simp [(h _).col]⟩
  have b x : Below z x := below_iff.2 (col_nonneg _)
  ⟨z, rfl, b z, Quotient.sound (And.intro (b 0) (.zero z))⟩

theorem random_law (X : L.Sheaf Unit) : Random (Λ := Lim (Lat L)) True (law X) :=
  .of_continuous (μ := fun v : L.Place => ⟨law X v, inferInstance⟩) (ProbabilityMeasure.continuous_iff_forall_continuous_integral.2 fun g => continuous_law X g.continuous) <|
    (random (p := True) (Lim.of (tor X))).steps.imp fun _ h => ⟨h.1, fun v u z => ae_add_measure_iff.2
      ⟨Measure.ae_smul_measure (by simp) _, Measure.ae_smul_measure (h.2 v u z) _⟩⟩

theorem col_sup_mul (p : IsLat P O) (r : IsLat R O) (a : Sheaf.Apart P X) (b : Sheaf.Apart R X) :
    (lat (P ⊔ R * X) O).col = (lat (P ⊔ R) O).col + cut X ⊤ (lat P (P ⊔ R)) := by
  have k := p.lower le_sup_left (p.sup r).le
  have l (P : L.Sheaf Unit) : P * X ≤ P := (mul_le_inf ..).trans inf_le_left
  rw [cut_top_lat k, (isLat_mod k X).col, (p.sup r).col, (p.upper le_sup_left (sup_le p.le ((l R).trans r.le))).col, (p.sup r).sat_eq, a.sup_mul b,
    sup_right_comm, sup_eq_right.2 (l P)]; ring

theorem col_mul_sup_mul (p : IsLat P O) (r : IsLat R O) (h : IsLat Y X) (a : Sheaf.Apart (O.prod (P.prod R)) (Y.prod X)) :
    (lat (P * X ⊔ R * Y) (O * X)).col = (lat (P ⊔ R) O).col + (lat P (P ⊔ R) ⊓ lat Y X).col := by
  simp only [apart_prod, prod_apart] at a; casesm* _ ∧ _
  have k := p.lower le_sup_left (p.sup r).le
  rw [lat_inf k h, (k.min h).col, (p.sup r).col, ((p.mul h.hi).sup (r.mul h)).col, Sheaf.Apart.sup_mul (J := Y) ‹_› ‹_›, ← sup_assoc,
    sup_eq_left.2 (p.lo.mul h).le]
  simp (disch := off_sites) only [height_mul, rk_mul, (p.sup r).sat_eq]
  have := p.pos; have := h.pos; field_simp; ring

theorem lintegral_wordMin (μ : ℕ → Measure ℝ≥0∞) [∀ i, IsProbabilityMeasure (μ i)] (J : ℕ → ℝ≥0∞) :
    ∫⁻ b, ∫⁻ e, wordMin m (fun k => min (J k) (J (k + 1) + b)) e ∂Measure.pi (fun i : Fin m => μ i) ∂μ m =
      ∫⁻ e, wordMin (m + 1) J e ∂Measure.pi fun i : Fin (m + 1) => μ i := by
  have k := (measurePreserving_piFinSuccAbove (fun i : Fin (m + 1) => μ i) (.last m)).symm
  have w : Measurable (wordMin (m + 1) J) := measurable_wordMin (by fun_prop) (by fun_prop)
  rw [← k.lintegral_comp w, lintegral_prod _ (by exact (w.comp k.measurable).aemeasurable)]
  simp [wordMin, wordMin_min, Fin.snocEquiv]

theorem lintegral_law (X : L.Sheaf Unit) {g : Spot (Lim (Lat L)) → ℝ≥0∞ → ℝ≥0∞} (m : Measurable (g · ∞)) {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b)
    (h : .ofReal a = ∫⁻ v, g v ∞) (k : .ofReal b = ∫⁻ v, ∫⁻ e, g v e ∂rand (Lim.of (own X)) v) :
    .ofReal (sheafCorank X * a + rk (sat X) * b) = ∫⁻ v : Spot (Lim (Lat L)), ∫⁻ e, g v e ∂law X v := by
  rw [ENNReal.ofReal_add (mul_nonneg (by simp) p) (mul_nonneg (by simp) q), ENNReal.ofReal_mul' p, ENNReal.ofReal_mul' q, h, k,
    ← lintegral_const_mul' _ _ (by simp), ← lintegral_const_mul' _ _ (by simp), ← lintegral_add_left (m.const_mul _)]
  exact lintegral_congr fun v => by rw [law_eq_smul_dirac_add_smul_rand]; simp; rfl

theorem col_wordSum (s : Separate I m) {O : ℕ → L.Sheaf Unit} {A : ℕ → ℕ → L.Sheaf Unit} {J : ℕ → IdealMonoid₂ (Lim (Lat L))} (l : ∀ n k, IsLat (A n k) (O n))
    (a : ∀ i < m, ∀ n k, Sheaf.Apart (A n k) (I i)) (t : ∀ k, Tends (fun n => lat (A n k) (O n)) (J k)) {c : ℝ}
    (h : Tendsto (fun n => (lat (wordSum I m (A n)) (O n)).col) (hyperfilter ℕ) (𝓝 c)) :
    .ofReal c = ∫⁻ v : Spot (Lim (Lat L)), ∫⁻ e, wordMin m (fun k => ord (J k) v) e ∂Measure.pi fun i : Fin m => law (I i) v := by
  induction m generalizing O A J c with
  | zero =>
    obtain ⟨z, e, b, k⟩ := t 0
    simp [wordMin, tendsto_nhds_unique h (e ▸ z.tendsto), ofReal_col b, k]
  | succ m ih =>
    rw [Nat.forall_lt_succ_right] at a
    have p n := isLat_wordSum (I := I) (m := m) (l n)
    have r n := isLat_wordSum (I := I) (m := m) fun k => l n (k + 1)
    let P n := wordSum I m (A n)
    let R n := wordSum I m fun k => A n (k + 1)
    obtain ⟨z, e, -⟩ := t 0
    have b n : col (lat (P n ⊔ R n) (O n)) + col (lat (P n) (P n ⊔ R n)) ≤ col (z.seq n) := by
      have u := (p n).sup (r n)
      simp only [e, col_eq, P, R, u.col, ((p n).lower le_sup_left u.le).col, (l n 0).col, u.sat_eq, ← add_div, sub_add_sub_cancel']
      gcongr; simp; exact height_anti (wordSum_le fun k => (l n k).le).1 ((p n).sat_eq.trans (l n 0).sat_eq.symm).le
    let N := z.ofLe _ fun n => (le_add_of_nonneg_right (col_nonneg _)).trans (b n)
    let M := z.ofLe _ fun n => (le_add_of_nonneg_left (col_nonneg _)).trans (b n)
    let g (v : Spot (Lim (Lat L))) b := ∫⁻ e, wordMin m (fun k => min (ord (J k) v) (ord (J (k + 1)) v + b)) e ∂Measure.pi fun i : Fin m => law (I i) v
    have mg : Measurable fun x : Spot (Lim (Lat L)) × ℝ≥0∞ => g x.1 x.2 :=
      let κ : ProbabilityTheory.Kernel (Spot (Lim (Lat L)) × ℝ≥0∞) _ := ⟨_, (measurable_of_weak (ProbabilityMeasure.continuous_pi.comp
        (continuous_pi fun i : Fin m => (random_law (I i)).continuous trivial))).comp measurable_fst⟩
      have : ProbabilityTheory.IsMarkovKernel κ := ⟨fun _ => Subtype.prop _⟩
      Measurable.lintegral_kernel_prod_right (κ := κ) (measurable_wordMin (by fun_prop) (by fun_prop))
    have lim {X} (u : ∀ n, Sheaf.Apart (P n) X) (w : ∀ n, Sheaf.Apart (R n) X) : Tendsto (fun n => (lat (P n ⊔ R n * X) (O n)).col) (hyperfilter ℕ) _ :=
      (N.tendsto.add ((M.tendsto.const_mul (sheafCorank X)).add ((Lim.of (own X) ⊓ M).tendsto.const_mul (rk (sat X))))).congr fun n => by
        rw [col_sup_mul (p n) (r n) (u n) (w n), cut_top_eq_cork_mul_add]; rfl
    have top : .ofReal (col N + col M) = ∫⁻ v, g v ∞ := by
      simpa [g] using ih s.init l a.1 t (c := col N + col M) (by simpa using lim (X := ⊥) (by simp) (by simp))
    have fin := ((Affine.const (col N)).add (.right M)).eq_lintegral (fun _ => add_nonneg (col_nonneg _) (col_nonneg _)) mg
      (fun v _ _ h => lintegral_mono fun e => by simp only [wordMin_min]; gcongr) (fun K => by
        choose Y X e k d using fun n => (K.rep.seq n).exists_off fun j => (O n).prod ((A n j).prod (I j))
        simp only [apart_prod] at d
        simp only [forall_and, apart_comm (F := Y _), apart_comm (F := X _), forall_const] at d
        obtain ⟨⟨oy, ay, iy⟩, ox, ax, ix⟩ := d
        have u n j := (l n j).mul (k n).hi (ax n j) (ox n) (ox n)
        have w n j := (l n j).mul (k n) (ay n j) (oy n) (ox n)
        simpa [g] using ih s.init (J := fun j => (J j + 0) ⊓ (J (j + 1) + K)) (fun n j => (u n j).sup (w n (j + 1)))
          (fun i h n j => ((a.1 i h n _).mul_left (ix n i).symm).sup_left ((a.1 i h n _).mul_left (iy n i).symm))
          (fun j => .sup (u · j) (w · _) ((t j).add (fun n => lat_add (l n j) (k n).hi (ax ..) (ox n) (ax ..) (ox n)) (.zero fun n => (k n).hi))
            ((t _).add (fun n => lat_add (l n _) (k n) (ay ..) (oy n) (ax ..) (ox n)) ⟨_, (funext e).symm, _, K.mk_rep⟩))
          ((N.tendsto.add (M ⊓ K.rep).tendsto).congr fun n => by
            rw [wordSum_sup s.init (fun i h _ => (a.1 i h n _).mul_left (ix n i).symm) fun i h _ => (a.1 i h n _).mul_left (iy n i).symm,
              wordSum_mul (fun i _ => ix n i) (ax n), wordSum_mul (fun i _ => iy n i) fun _ => ay n _,
              col_mul_sup_mul (p n) (r n) (k n) (by simp [apart_prod, prod_apart, apart_wordSum, oy, ay, iy, ox, ax, ix]), e]; rfl)) (Lim.of (own (I m)))
    have e : c = sheafCorank (I m) * (col N + col M) + rk (sat (I m)) * (col N + col (M ⊓ Lim.of (own (I m)))) := by
      rw [tendsto_nhds_unique h (lim (fun n => apart_wordSum s.last (a.2 n)) fun n => apart_wordSum s.last fun _ => a.2 n _), sheafCorank_unit, col_comm]; ring
    rw [e, lintegral_law (I m) (g := g) (Measurable.of_uncurry_right (f := g) mg) (add_nonneg (col_nonneg _) (col_nonneg _))
      (add_nonneg (col_nonneg _) (col_nonneg _)) top fin]
    exact lintegral_congr fun v => lintegral_wordMin (fun i => law (I i) v) fun k => ord (J k) v

theorem law_words (s : Separate I m) (k) (v : L.Place) : law (words I m k) v = (Measure.pi fun i : Fin m => law (I i) v).map (wordOrder k) := by
  obtain ⟨Ψ, d, t⟩ := dens_tail (words I m k)
  refine ext_of_real_Ioi (by simp [Measure.map_apply (measurable_wordOrder k)]) fun _ => d.unique ((Random.pi (fun i : Fin m => random_law (I i))
    (continuous_wordOrder k) fun u e h => Finset.inf_induction (p := (· ∈ grid u)) (by simp) (fun _ a _ b => min_rec' (· ∈ grid u) a b)
      fun _ _ => sum_mem fun i _ => h i).density (fun z => ge_of_tendsto' (t z) fun _ => cut_nonneg ..) fun z b => ?_) (fun _ => rfl) v
  choose Y X e l a using fun n => (z.seq n).exists_off I
  simp only [lintegral_map (f := (min · _)) (measurable_id.min measurable_const) (measurable_wordOrder k)]
  have c n j : (if j = k then ⊤ else ⊥) * X n ⊔ Y n = if j = k then X n else Y n := by split <;> simp [(l n).le]
  have u j (F : L.Sheaf Unit) : Sheaf.Apart (if j = k then ⊤ else ⊥ : L.Sheaf Unit) F := by split <;> simp
  rw [col_wordSum s (O := X) (A := fun n j => (if j = k then ⊤ else ⊥) * X n ⊔ Y n) (J := fun j => if j = k then 0 else .mk b)
    (fun n j => by rw [c]; split; exacts [(l n).hi, l n]) (fun i _ n j => ((u ..).mul_left (a n i).2).sup_left (a n i).1)
    (fun j => by simp only [c]; split; exacts [.zero fun n => (l n).hi, ⟨z, (funext e).symm, b, rfl⟩]) ((t z).congr fun n => ?_)]
  · refine lintegral_congr_ae ((col_rep_eq_zero (J := 0)).1 (le_of_eq (by simpa using IdealMonoid₂.col_rep_add (0 : IdealMonoid₂ (Lim (Lat L))) 0)) |>.mono fun v h => lintegral_congr fun e => ?_)
    convert wordMin_min (fun j => if j = k then 0 else ∞) (fun _ => 0) (ord (.mk b) v) e using 2 with j
    · ext j; split <;> simp [h]
    · rw [wordMin_single]
    · simp [wordMin_const]
  · rw [wordSum_sup s (fun i _ j => (u ..).mul_left (a n i).2) fun i _ _ => (a n i).1, wordSum_mul (fun i _ => (a n i).2.symm) (u · _), wordSum_single,
      wordSum_const, ← e, cut_top_lat (l n) (apart_words (fun i _ => (a n i).1.symm) k).symm (apart_words (fun i _ => (a n i).2.symm) k).symm, mul_comm]

theorem sup_inf_laws (a : Sheaf.Apart X F) (b : Sheaf.Apart X G) (l : F ≤ G) :
    (∀ v x, tail (F ⊔ G ⊓ X.pow ι) v x = tail G v x + (tail F v x - tail G v x) * tail X v x) ∧
      hid (F ⊔ G ⊓ X.pow ι) = sheafCorank X * hid F + rk (sat X) * hid G + (rk (sat G) - rk (sat F)) * hid X := by
  obtain ⟨⟨-, -, s, h⟩, -, p, t, k⟩ := pow_laws a, pow_laws b
  have e : G ⊓ (F ⊔ X.pow ι) = F ⊔ G ⊓ X.pow ι := by rw [inf_comm, sup_inf_assoc_of_le _ l, inf_comm]
  have e' : G ⊔ (F ⊔ X.pow ι) = G ⊔ X.pow ι := by order
  have q : Pure G (F ⊔ X.pow ι) := pure_iff.2 fun v x => by
    have := lenTo_sup_sub_le (inf_le_right : G ⊓ X.pow ι ≤ _) F v x
    simp only [sup_comm _ F] at this
    rw [e, e']; linarith [pure_iff.1 p v x]
  have r := hiddenDegree_sup_add_inf q
  simp only [Pure, e, e', s, t, h, k] at q r
  exact ⟨fun v x => by linarith [q v x], by simp [sheafCorank] at r ⊢; linarith⟩

theorem tail_sorted (h : Separate I m) {v a s} (hs : ∀ i < m, tail (I i) v a = s) (k) : tail (sorted I m k) v a = 1 - binTail (1 - s) m k := by
  induction m generalizing k with
  | zero => cases k <;> simp
  | succ m ih =>
    obtain _ | k := k; simp
    rw [Nat.forall_lt_succ_right] at hs
    rw [sorted_succ, ← pow_unit (I m), (sup_inf_laws (apart_sorted h.last _).symm (apart_sorted h.last _).symm (sorted_antitone I m k.le_succ)).1,
      ih h.init hs.1, ih h.init hs.1, hs.2, binTail_succ]; ring

theorem hiddenLength_sorted_le (h : Separate I m) {r d} (hr : ∀ i < m, rk (sat (I i)) = r) (hd : ∀ i < m, hid (I i) = d) (k) :
    rk (sat (sorted I m k)) = binTail r m k ∧ hid (sorted I m k) ≤ m * (1 - binTail r (m - 1) k) * d := by
  induction m generalizing k with
  | zero => cases k <;> simp
  | succ m ih =>
    obtain _ | k := k; simp
    rw [Nat.forall_lt_succ_right] at hr hd
    have ih := ih h.init hr.1 hd.1
    have a := apart_sorted h.last
    have l := sorted_antitone I m k.le_succ
    rw [sorted_succ, ← pow_unit (I m), (sup_inf_laws (a _).symm (a _).symm l).2, Hom.map_sup, Hom.map_inf, Lax.map_pow,
      rk_sup_inf_pow (a _).indep (a _).indep (sat.mono l), (ih _).1, (ih _).1]
    refine ⟨by rw [hr.2, binTail_succ]; ring, ?_⟩
    have x := mul_le_mul_of_nonneg_left (ih (k + 1)).2 (sheafCorank_nonneg (I m))
    have y := mul_le_mul_of_nonneg_left (ih k).2 (rk_nonneg (sat (I m)))
    simp only [sheafCorank_unit, hr.2, hd.2] at x y ⊢
    cases m <;> simp [binTail_succ] at x y ⊢ <;>
      linarith [mul_le_mul_of_nonneg_right (rk_le_one _) (hd.2 ▸ hiddenDegree_nonneg _) |> ((ih k).1 ▸ · : _ → binTail r _ k * d ≤ 1 * d)]

theorem hid_sup_eq_of_sat_eq (l : F ≤ G) (s : sat F = sat G) (h : hid F = hid G) (H : L.Sheaf ι) : hid (F ⊔ H) = hid (G ⊔ H) := by
  have a : sat G ≤ sat ((F ⊔ H) ⊓ G) := by simp [s]
  have e : F ⊔ H ⊔ G = G ⊔ H := by order
  have := integral_congr_ae (locLen_congr inf_le_right a (sup_le_sup_right l H) (by simp [s]) fun z => by rw [cut_inf, ← e, cut_sup])
  simp only [integral_sub, integrable, integral_locLen] at this
  linarith [e ▸ height_sup_add_inf (F ⊔ H) G, hiddenLength_anti inf_le_right a, hiddenLength_anti (le_inf le_sup_left l : F ≤ (F ⊔ H) ⊓ G) (by simp [s])]

theorem hiddenLength_words (h : Separate I m) (k) : hid (words I m k) = hid (sorted I m k) := by
  induction m generalizing k with
  | zero => cases k <;> simp
  | succ m ih =>
    obtain _ | k := k; simp
    have a := apart_words h.last k
    have e := (sup_inf_laws (F := ⊥) (by simp) (apart_sorted h.last k).symm bot_le).2
    simp [pow_unit] at e
    rw [words_succ, sorted_succ, hid_sup_eq_of_sat_eq (words_le_sorted ..) (sat_words h.init _) (ih h.init _), sup_comm, sup_comm (sorted ..)]
    refine hid_sup_eq_of_sat_eq ((mul_le_inf ..).trans (inf_le_inf_right _ (words_le_sorted ..))) (by simp [sat_mul a, sat_words h.init]) ?_ _
    rw [e, Sheaf.mul_def, smul_def, hiddenDegree_reindex, product_of_law a fun v => (product_laws a v).1, ih h.init, sat_words h.init]

end GaussianFoundations.Places.Proof
