import GaussianModel.Foundations.Slopes.Height

noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L : Lin} [Ranked L] [Degrees L] {ι κ α : Type} [Finite ι] [Finite κ] {X Y : L.Sub ι} {Z : L.Sub κ}
  {D D' : ι → L.Div} {E : κ → L.Div} {U V : L.Div} {f : Mat ι κ}

theorem divisor_degree_nonneg (h : 0 ≤ V) : 0 ≤ ddeg V := Divisors.degree_nonneg _ _ h
@[gcongr] theorem divisor_degree_mono (h : U ≤ V) : ddeg U ≤ ddeg V := by simpa using divisor_degree_nonneg (sub_nonneg.2 h)

theorem Lin.Div.le_def : U ≤ V ↔ ∀ p, U.1 p ≤ V.1 p := .rfl
@[simp] theorem Lin.Div.sup_apply (p) : (U ⊔ V).1 p = max (U.1 p) (V.1 p) := rfl
@[simp] theorem Lin.Div.inf_apply (p) : (U ⊓ V).1 p = min (U.1 p) (V.1 p) := rfl
@[simp] theorem Lin.Div.abs_apply (p) : |V|.1 p = |V.1 p| := rfl

theorem isBundle_induction {p : L.Sub ι → Prop} (c : IsClosed {X | p X}) (h : ∀ X, Bdl X → p X) (X) : p X := Degrees.dense.induction h c X

theorem eq_of_eq_on_bundle₂ {F G : L.Sub ι → ℝ} (h : ∀ X, Bdl X → F X = G X) (c : Continuous F := by fun_prop) (c' : Continuous G := by fun_prop) :
    ∀ X, F X = G X := isBundle_induction (isClosed_eq c c') h
theorem le_of_le_on_bundle {F G : L.Sub ι → ℝ} (h : ∀ X, Bdl X → F X ≤ G X) (c : Continuous F := by fun_prop) (c' : Continuous G := by fun_prop) :
    ∀ X, F X ≤ G X := isBundle_induction (isClosed_le c c') h

export Degrees (vol_bot vol_add)
attribute [simp] vol_bot

theorem vol_add_const (D : ι → L.Div) (V : L.Div) (X : L.Sub ι) : vol (fun i => D i + V) X = vol D X + rk X * ddeg V := vol_add ..
@[simp] theorem vol_zero' (X : L.Sub ι) : vol (0 : ι → L.Div) X = 0 := vol_zero X
@[simp] theorem vol_const (V : L.Div) (X : L.Sub ι) : vol (fun _ => V) X = rk X * ddeg V := by simpa using vol_add_const 0 V X
@[simp] theorem deg_zero (X : L.Sub ι) : deg 0 X = -ht X := by simp [deg]
@[simp] theorem deg_const (V : L.Div) (X : L.Sub ι) : deg (fun _ => V) X = rk X * ddeg V - ht X := by simp [deg]
@[simp] theorem deg_bot (D : ι → L.Div) : deg D ⊥ = 0 := by simp [deg]
theorem deg_add_const (D : ι → L.Div) (V : L.Div) (X : L.Sub ι) : deg (fun i => D i + V) X = deg D X + rk X * ddeg V := by
  rw [deg, deg, vol_add_const]; ring
theorem deg_le_vol (D : ι → L.Div) (h : Bdl X) : deg D X ≤ vol D X := sub_le_self _ (ht_nonneg h)

theorem deg_prod (D : ι → L.Div) (E : κ → L.Div) (h : Bdl X) (h' : Bdl Z) : deg (Sum.elim D E) (X.prod Z) = deg D X + deg E Z := by
  simp only [deg, ht_prod h h', vol_prod]; ring

theorem deg_exact (i : f.Integral D E) (h : Bdl X) : deg D X ≤ deg D (X ⊓ ker f) + deg E (X.map f) := Degrees.exact i h

theorem deg_le_map (i : f.Integral D E) (h : Bdl X) (inj : ∀ x ∈ X, f.app x = 0 → x = 0) : deg D X ≤ deg E (X.map f) := by
  simpa [show X ⊓ ker f = ⊥ from le_bot_iff.1 fun x hx => inj x hx.1 hx.2] using deg_exact i h

theorem deg_map_eq {g : Mat κ ι} (i : f.Integral D E) (j : g.Integral E D) (h : Bdl X) (e : ∀ x ∈ X, g.app (f.app x) = x) :
    deg E (X.map f) = deg D X := by
  refine le_antisymm ((deg_le_map j (Bdl.map h) ?_).trans_eq ?_) (deg_le_map i h fun x hx z => by rw [← e x hx, z, map_zero])
  · rintro _ ⟨x, hx, rfl⟩ z; rw [← e x hx, z, map_zero]
  · congr 1; ext x; simp only [mem_map]; grind

theorem deg_reindex (e : ι ≃ κ) (E : κ → L.Div) (h : Bdl X) : deg E (X.reindex e) = deg (fun i => E (e i)) X := by
  rw [reindex_eq_map]; exact deg_map_eq (g := .pull e) (.pull (by simp)) (.pull (by simp)) h (by simp)

theorem vol_map_eq {g : Mat κ ι} (i : f.Integral D E) (j : g.Integral E D) (e : ∀ x : ι → L.M, g.app (f.app x) = x) :
    ∀ X : L.Sub ι, vol E (X.map f) = vol D X := eq_of_eq_on_bundle₂ fun X h => by
  simpa [deg, ht_map_eq g h fun x _ => e x] using deg_map_eq i j h fun x _ => e x

theorem vol_reindex (e : ι ≃ κ) (E : κ → L.Div) (X : L.Sub ι) : vol E (X.reindex e) = vol (fun i => E (e i)) X := by
  rw [reindex_eq_map]; exact vol_map_eq (g := .pull e) (.pull (by simp)) (.pull (by simp)) (by simp) X

theorem vol_sigma [Fintype α] {ι : α → Type} [∀ a, Finite (ι a)] (D : (Σ a, ι a) → L.Div) (X : ∀ a, L.Sub (ι a)) :
    vol D (sigma X) = ∑ a, vol (fun i => D ⟨a, i⟩) (X a) :=
  sigma_sum ⟨fun _ => True, ⟨⟩, fun _ => id, id, id⟩ (fun D X => vol D X) vol_bot (fun e D X _ => vol_reindex e D X)
    (fun _ _ _ _ _ _ => vol_prod ..) D X fun _ => ⟨⟩

theorem vol_pi [Fintype α] (D : α × ι → L.Div) (X : α → L.Sub ι) : vol D (pi X) = ∑ a, vol (fun i => D (a, i)) (X a) := by
  rw [show pi X = (sigma X).reindex (Equiv.sigmaEquivProd α ι) by ext; simp, vol_reindex, vol_sigma]; rfl
theorem vol_right [Fintype α] (D : α × ι → L.Div) (X : L.Sub ι) : vol D (X.right α) = ∑ a, vol (fun i => D (a, i)) X := vol_pi ..
theorem vol_left [Fintype α] (D : ι × α → L.Div) (X : L.Sub ι) : vol D (X.left α) = ∑ a, vol (fun i => D (i, a)) X := by
  rw [show X.left α = (X.right α).reindex (.prodComm α ι) by ext; simp, vol_reindex, vol_right]; rfl
theorem vol_pow [Fintype α] (D : α → L.Div) (Q : L.Sub Unit) : vol D (Q.pow α) = rk Q * ∑ a, ddeg (D a) := by
  rw [show Q.pow α = (Q.right α).reindex (.prodPUnit α) by ext; simp, vol_reindex, vol_right]; simp [Finset.mul_sum]
theorem vol_top [Fintype α] (D : α → L.Div) : vol D (⊤ : L.Sub α) = ∑ a, ddeg (D a) := by
  rw [show (⊤ : L.Sub α) = pow α ⊤ by ext; simp, vol_pow]; simp

theorem deg_top [Fintype α] (D : α → L.Div) : deg D ⊤ = ∑ a, ddeg (D a) := by simp [deg, vol_top]
theorem deg_sigma [Fintype α] {ι : α → Type} [∀ a, Finite (ι a)] (D : (Σ a, ι a) → L.Div) {X : ∀ a, L.Sub (ι a)} (h : ∀ a, Bdl (X a)) :
    deg D (sigma X) = ∑ a, deg (fun i => D ⟨a, i⟩) (X a) := by simp [deg, vol_sigma, ht_sigma h]
theorem deg_pi [Fintype α] (D : α × ι → L.Div) {X : α → L.Sub ι} (h : ∀ a, Bdl (X a)) :
    deg D (pi X) = ∑ a, deg (fun i => D (a, i)) (X a) := by simp [deg, vol_pi, ht_pi h]

theorem deg_fibre (i : f.Integral D E) (h : Bdl X) (hZ : Bdl Z) : deg D X + deg E Z ≤ deg D (X ⊓ Z.comap f) + deg E (X.map f ⊔ Z) := by
  rw [← deg_prod D E h hZ, ← map_fibre, ← map_fst_fibre]
  refine (deg_exact ((i.comp .fst).add .snd) (Bdl.prod h hZ)).trans (add_le_add (deg_le_map .fst (by in_class) fun x hx z => ?_) le_rfl)
  have e : (f.comp .fst + .snd).app x = 0 := hx.2
  rw [Mat.add_app, Mat.comp_app, z, map_zero, zero_add] at e
  simp only [Mat.pull_app] at e z
  ext (i | i); exacts [congrFun z i, congrFun e i]

theorem rk_fibre {L : Lin} [Ranked L] (f : Mat ι κ) (X : L.Sub ι) (Z : L.Sub κ) : rk (X ⊓ Z.comap f) + rk (X.map f ⊔ Z) = rk X + rk Z := by
  have := rk_exact f (X ⊓ Z.comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (comap_mono f bot_le)] at this
  linarith [rk_exact f X, rk_sup_add_inf (X.map f) Z]

theorem deg_sup_add_inf (D : ι → L.Div) (h : Bdl X) (h' : Bdl Y) : deg D X + deg D Y ≤ deg D (X ⊔ Y) + deg D (X ⊓ Y) := by
  simpa [add_comm] using deg_fibre (.refl D) h h'

theorem vol_sub_mono (l : ∀ i, D i ≤ D' i) (h : X ≤ Y) : vol D' X - vol D X ≤ vol D' Y - vol D Y := by
  suffices ∀ X Y : L.Sub ι, vol D' X - vol D X ≤ vol D' (X ⊔ Y) - vol D (X ⊔ Y) by simpa only [sup_eq_right.2 h] using this X Y
  refine fun X => le_of_le_on_bundle fun Y hY => ?_
  revert X
  refine le_of_le_on_bundle fun X hX => ?_
  have := deg_fibre (.one l) (Bdl.sup hX hY) hX
  rw [comap_one, Lin.Sub.map_one, inf_eq_right.2 le_sup_left, sup_eq_left.2 (le_sup_left : X ≤ X ⊔ Y)] at this
  unfold deg at this; linarith

theorem vol_mono (l : ∀ i, D i ≤ D' i) (X : L.Sub ι) : vol D X ≤ vol D' X := by simpa using vol_sub_mono l (bot_le (a := X))
theorem deg_mono (l : ∀ i, D i ≤ D' i) (X : L.Sub ι) : deg D X ≤ deg D' X := sub_le_sub_right (vol_mono l X) _

theorem vol_sub_sub_le (l : ∀ i, D i + U ≤ D' i) (l' : ∀ i, D' i ≤ D i + V) (X Y : L.Sub ι) :
    (vol D' X - vol D X) - (vol D' Y - vol D Y) ≤ ddeg V * exc X Y - ddeg U * exc Y X := by
  have h1 := vol_sub_mono l (le_sup_left : X ≤ X ⊔ Y)
  have h2 := vol_sub_mono l' (le_sup_right : Y ≤ X ⊔ Y)
  simp only [vol_add_const] at h1 h2
  rw [exc, exc, sup_comm Y]; linarith

theorem vol_sub_le (l : ∀ i, U ≤ D i) (l' : ∀ i, D i ≤ V) (X Y : L.Sub ι) : vol D X - vol D Y ≤ ddeg V * exc X Y - ddeg U * exc Y X := by
  simpa using vol_sub_sub_le (D := 0) (D' := D) (U := U) (V := V) (by simpa) (by simpa) X Y

theorem le_vol_sub_of_le (l : ∀ i, V ≤ D i) (h : X ≤ Y) : ddeg V * (rk Y - rk X) ≤ vol D Y - vol D X := by
  have := vol_sub_mono l h
  simp only [vol_const] at this; linarith

theorem vol_sub_le_of_le (l : ∀ i, D i ≤ V) (h : X ≤ Y) : vol D Y - vol D X ≤ ddeg V * (rk Y - rk X) := by
  have := vol_sub_mono l h
  simp only [vol_const] at this; linarith

theorem abs_vol_sub_sub_le (l : ∀ i, |D' i - D i| ≤ V) (X Y : L.Sub ι) :
    |(vol D' X - vol D X) - (vol D' Y - vol D Y)| ≤ ddeg V * dist X Y := by
  have H := vol_sub_sub_le (D := D) (D' := D') (U := -V) (V := V) (fun i => le_sub_iff_add_le'.1 (neg_le.1 (abs_le'.1 (l i)).2))
    fun i => sub_le_iff_le_add'.1 (abs_le'.1 (l i)).1
  simp only [map_neg] at H
  rw [abs_le, dist_eq_excess_add_excess]; constructor <;> linarith [H X Y, H Y X]

theorem abs_vol_sub_le (l : ∀ i, |D i| ≤ V) (X Y : L.Sub ι) : |vol D X - vol D Y| ≤ ddeg V * dist X Y := by
  simpa using abs_vol_sub_sub_le (D := 0) (D' := D) (V := V) (by simpa) X Y

theorem abs_vol_sub_vol_le (l : ∀ i, |D' i - D i| ≤ V) (X : L.Sub ι) : |vol D' X - vol D X| ≤ ddeg V * rk X := by
  simpa [dist_eq_rk] using abs_vol_sub_sub_le l X ⊥

theorem abs_vol_sub_vol_le_sum [Fintype α] (D D' : α → L.Div) (X : L.Sub α) : |vol D' X - vol D X| ≤ ∑ a, ddeg |D' a - D a| := by
  have H (D D' : α → L.Div) : vol D' X - vol D X ≤ ∑ a, ddeg |D' a - D a| := by
    have h1 := vol_sub_mono (D := D) (fun a => le_add_of_nonneg_right (abs_nonneg (D' a - D a))) (le_top (a := X))
    have h2 := vol_mono (fun a => sub_le_iff_le_add'.1 (le_abs_self (D' a - D a))) X
    simp only [vol_top, map_add, Finset.sum_add_distrib] at h1; linarith
  exact abs_sub_le_iff.2 ⟨H D D', by simpa only [abs_sub_comm] using H D' D⟩

theorem exists_abs_le (D : ι → L.Div) : ∃ V, 0 ≤ V ∧ ∀ i, |D i| ≤ V :=
  let ⟨V, h⟩ := Finite.exists_le fun i => |D i|; ⟨V ⊔ 0, le_sup_right, fun i => le_sup_of_le_left (h i)⟩

theorem isClosed_le_deg (D : ι → L.Div) (c : ℝ) : IsClosed {X | Bdl X ∧ c ≤ deg D X} := by
  refine IsSeqClosed.isClosed fun Z X h t => ?_
  exact (bdl_and_height_le_of_tendsto t ((((continuous_vol D).tendsto X).comp t).sub_const c)
    (.of_forall fun n => (h n).imp_right le_sub_comm.1)).imp_right le_sub_comm.1

theorem deg_diag (D D' : ι → L.Div) (h : Bdl X) : deg (Sum.elim D D') (X.map (.pair (1 : Mat ι ι) 1)) = deg (D ⊓ D') X := by
  have := Fintype.ofFinite ι
  have i : (Mat.pair 1 1).Integral (D ⊓ D') (Sum.elim D D') := .pair (.one fun _ => inf_le_left) (.one fun _ => inf_le_right)
  have top : deg (Sum.elim D D') (map (.pair (1 : Mat ι ι) 1) ⊤) = deg (D ⊓ D') ⊤ := by
    rw [deg, (Neutral.map Neutral.top).2, sub_zero, deg_top,
      show map (.pair (1 : Mat ι ι) 1) ⊤ = (pi fun _ : ι => (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit))).reindex
        ((Equiv.prodSumDistrib ..).trans (.sumCongr (.prodPUnit ι) (.prodPUnit ι))) from ?_, vol_reindex, vol_pi]
    · refine Finset.sum_congr rfl fun i _ => .trans ?_ (Degrees.vol_diagonal (D i) (D' i))
      congr 1; funext u; cases u <;> rfl
    · ext x; simp [funext_iff, sub_eq_zero]
      exact ⟨by grind, fun h => ⟨_, fun _ => rfl, h⟩⟩
  refine le_antisymm ?_ (deg_le_map i h fun x _ z => by simpa [funext_iff] using z)
  have := deg_fibre i Bdl.top (Bdl.map (f := .pair 1 1) h)
  rw [sup_eq_left.2 (map_mono _ le_top), top, top_inf_eq, comap_map,
    show (ker (.pair (1 : Mat ι ι) 1) : L.Sub ι) = ⊥ by ext; simp [funext_iff], sup_bot_eq] at this
  linarith

theorem vol_diag (D D' : ι → L.Div) : ∀ X : L.Sub ι, vol (Sum.elim D D') (X.map (.pair (1 : Mat ι ι) 1)) = vol (D ⊓ D') X :=
  eq_of_eq_on_bundle₂ fun X h => by simpa [deg, ht_map_eq (f := .pair 1 1) .fst h (by simp)] using deg_diag D D' h

theorem deg_sup_sup (D D' : ι → L.Div) (h : Bdl X) (h' : Bdl Y) : deg D X + deg D' Y ≤ deg (D ⊔ D') (X ⊔ Y) + deg (D ⊓ D') (X ⊓ Y) := by
  rw [← deg_prod D D' h h', ← deg_diag D D' (Bdl.inf h h'), add_comm]
  refine (deg_exact (f := .fst - .snd) (E := D ⊔ D') (.sub (.pull fun _ => le_sup_left) (.pull fun _ => le_sup_right)) (Bdl.prod h h')).trans_eq ?_
  congr 2
  · refine le_antisymm (fun x hx => ?_) (map_le_iff.2 fun x hx => by simpa using hx)
    have e i : x (.inr i) = x (.inl i) := by simp_all [funext_iff, sub_eq_zero]
    exact ⟨fun i => x (.inl i), by simpa [e] using hx.1, by simp [funext_iff, e]⟩
  · refine le_antisymm (map_le_iff.2 fun x hx => ?_) (sup_le (fun x hx => ⟨Sum.elim x 0, by simpa [funext_iff] using hx⟩)
      fun x hx => ⟨Sum.elim 0 (-x), mem_prod.2 ⟨zero_mem X, neg_mem hx⟩, by simp [funext_iff]⟩)
    rw [mem_comap, Mat.sub_app]; exact sub_mem (le_sup_left (a := X) hx.1) (le_sup_right (a := X) hx.2)

theorem vol_sup_add_inf (D D' : ι → L.Div) : ∀ X : L.Sub ι, vol D X + vol D' X ≤ vol (D ⊔ D') X + vol (D ⊓ D') X := le_of_le_on_bundle fun X h => by
  have := deg_sup_sup D D' h h
  simp only [sup_idem, inf_idem, deg] at this; linarith

theorem vol_local (F : ι → L.Div) (h : ∀ i, |D i| ≤ U) (h' : ∀ i, |D' i| ≤ V) (dis : U ⊓ V = 0) (X : L.Sub ι) :
    vol (F + D + D') X + vol F X = vol (F + D) X + vol (F + D') X := by
  have key {A B A' B' : ι → L.Div} (e : ∀ i p, |(D i).1 p| ≤ U.1 p → |(D' i).1 p| ≤ V.1 p → min (U.1 p) (V.1 p) = 0 →
      max ((A i).1 p) ((B i).1 p) = (A' i).1 p ∧ min ((A i).1 p) ((B i).1 p) = (B' i).1 p) : vol A X + vol B X ≤ vol A' X + vol B' X := by
    have e i p := e i p (h i p) (h' i p) (congrArg (·.1 p) dis)
    convert vol_sup_add_inf A B X using 3 <;> ext i p
    exacts [(e i p).1.symm, (e i p).2.symm]
  have h1 := @key (F + D + D') (fun i => F i + (V - U)) (fun i => (F + D) i + V) (fun i => (F + D') i + -U) (by simp; grind)
  have h2 := @key (fun i => (F + D) i + V) (fun i => (F + D') i + U) (fun i => F i + (V + U)) (F + D + D') (by simp; grind)
  simp only [vol_add_const, map_add, map_sub, map_neg] at h1 h2; linarith

theorem vol_add_of_disjoint (h : ∀ i, |D i| ≤ U) (h' : ∀ i, |D' i| ≤ V) (dis : U ⊓ V = 0) (X : L.Sub ι) :
    vol (D + D') X = vol D X + vol D' X := by simpa using vol_local 0 h h' dis X

theorem deg_perm {L : Lin} [Sited L] [Degrees L] [Invariant L] {X : L.Sub ι} (g) (D : ι → L.Div) (h : Bdl X) : deg D (perm g X) = deg D X := by
  rw [deg, deg, ht_perm g h, vol_perm]

end GaussianFoundations
