-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sheaves.MonoidAction
import GaussianModel.Foundations.Ultralimits.SubquotientRank

noncomputable section
namespace GaussianFoundations.Places.Thin
open Lin.Sub Sheaf
variable {L : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

theorem excess_ker_add_excess_map_le [Ranked L] (f : Mat ι κ) (X Y : L.Sub ι) : exc (X ⊓ ker f) (Y ⊓ ker f) + exc (X.map f) (Y.map f) ≤ exc X Y := by
  rw [exc, exc, exc, ← Lin.Sub.map_sup]
  linarith [rk_exact f (X ⊔ Y), rk_exact f Y, rk_mono (show X ⊓ ker f ⊔ Y ⊓ ker f ≤ (X ⊔ Y) ⊓ ker f by order)]

/-- Structure for torsion linear algebra with fields `sat_le`. See `Places.Thin.Slice.rk_len`. -/
structure Slice (L : Lin) [World L] [Sheaves L] extends Subquot (Core.lin L) Unit where
  sat_le : sat top ≤ sat bot

namespace Slice
variable [World L] [Sheaves L] (N : Slice L) {A B : L.Sheaf κ} {F F' : L.Sheaf ι} {r ε : ℝ}

/-- `len N.top N.bot`, as used in `Places.Thin.Slice.length_pos`, `Places.Thin.Slice.exc_lax_eq_len_div_length`. -/
def length : ℝ := len N.top N.bot

theorem length_pos : 0 < N.length := by rw [length, len_of_ge N.lt.le]; exact sub_pos.2 (height_lt N.lt N.sat_le)

theorem sat_raise_le (Y Z : N.lin.Sub ι) : sat (N.raise Y) ≤ sat (N.raise Z) := by
  refine (sat.mono (N.raise_le Y)).trans (le_trans ?_ (sat.mono (N.le_raise Z)))
  rw [Lax.map_pow, Lax.map_pow]; exact fun x h => mem_pow.2 fun i => N.sat_le (mem_pow.1 h i)

instance : Ranked N.lin :=
  .of (fun {ι} _ Y => len (N.raise Y) (N.bot.pow ι) / N.length) (by simpa [length] using div_self N.length_pos.ne')
    (fun {ι κ} _ _ f Y => by
      rw [← add_div, N.raise_map, len_sup_self, len_map, N.raise_inf, N.raise_comap, N.raise_bot, inf_comm _ (N.top.pow ι), ← inf_assoc,
        inf_eq_left.2 (N.raise_le Y), add_comm, ← len_inf_eq, inf_eq_right.2 (pow_le_comap ..)])
    (by
      intro ι _ Y Z h
      refine div_lt_div_of_pos_right ?_ N.length_pos
      rw [len_of_ge (N.le_raise _), len_of_ge (N.le_raise _)]
      exact sub_lt_sub_left (height_lt (by simpa only [lt_iff_le_not_ge, N.raise_le_iff] using h) (N.sat_raise_le ..)) _)

theorem rk_len (Y : N.lin.Sub ι) : rk Y = len (N.raise Y) (N.bot.pow ι) / N.length := dite_eq_left ‹Finite ι›

theorem raise_lax_of_le (h : A ≤ N.top.pow κ) : N.raise (N.lax A) = A ⊔ N.bot.pow κ := by rw [N.raise_lax, inf_eq_left.2 h]

theorem exc_lax_eq_len_div_length (h : A ≤ N.top.pow κ) (Z : N.lin.Sub κ) : exc (N.lax A) Z = len A (N.raise Z) / N.length := by
  rw [exc, rk_len, rk_len, N.raise_sup, N.raise_lax_of_le h, sup_assoc, sup_eq_right.2 (N.le_raise Z), len_sup_eq,
    sup_eq_left.2 (N.le_raise Z)]; ring

theorem lax_map (f : Mat κ μ) (h : A ≤ N.top.pow κ) : N.lax (A.map f) = (N.lax A).map f := by
  rw [← N.raise_inj, N.raise_map, N.raise_lax_of_le h, N.raise_lax_of_le (map_le_iff.2 (h.trans (pow_le_comap ..))), Lin.Sub.map_sup,
    sup_assoc, sup_of_le_right (map_le_iff.2 (pow_le_comap N.bot f))]

theorem raise_left (Z : N.lin.Sub κ) : N.raise (Z.left ι) = (N.raise Z).left ι := by
  conv_lhs => rw [← N.lax_raise Z, ← Lax.map_left]
  rw [N.raise_lax_of_le, sup_eq_left] <;> rw [← pow_left] <;> gcongr <;> simp

/-- `N.lax (N.top • F)`, as used in `Places.Thin.Slice.rk_image`, `Places.Thin.Slice.image_top`. -/
def image (F : L.Sheaf ι) : N.lin.Sub ι := N.lax (N.top • F)

/-- `N.lax (N.raise Y ⊠ F)`, as used in `Places.Thin.Slice.mul_lax`, `Places.Thin.Slice.top_mul`. -/
def mul (Y : N.lin.Sub κ) (F : L.Sheaf ι) : N.lin.Sub (κ × ι) := N.lax (N.raise Y ⊠ F)

/-- Conditions for torsion linear algebra with fields `top`, `bot`. See `Places.Thin.Slice.mul_lax`. -/
structure Avoids (F : L.Sheaf ι) : Prop where
  top : Sheaf.Apart N.top F
  bot : Sheaf.Apart N.bot F

/-- Construction for torsion linear algebra used in `Places.Thin.Slice.mul_map`, `Places.Thin.Slice.map_mul`. -/
def Off (F : L.Sheaf ι) : Class N.lin where
  Mem Y := N.Avoids F → Sheaf.Apart (N.raise Y) F
  top := fun ⟨_, _⟩ => by rw [N.raise_top]; apart
  inf h h' a := by rw [N.raise_inf]; exact (h a).inf_left (h' a)
  map h a := by have := h a; have := a.bot; rw [N.raise_map]; apart
  comap h a := by have := h a; have := a.top; rw [N.raise_comap]; apart

variable {N} {Y Z : N.lin.Sub κ}

@[simp] theorem image_top : N.image (⊤ : L.Sheaf ι) = ⊤ := by rw [image, Sheaf.smul_top, ← N.raise_top, N.lax_raise]
@[simp] theorem image_bot : N.image (⊥ : L.Sheaf ι) = ⊥ := by simp [image]

theorem image_mono (a : N.Avoids F') (h : F ≤ F') : N.image F ≤ N.image F' := N.lax.mono (Sheaf.smul_le_smul_right a.top h)

theorem image_map (a : N.Avoids F) (f : Mat ι κ) : N.image (F.map f) = (N.image F).map f := by
  rw [image, smul_map f a.top, N.lax_map f (smul_le_pow ..), image]

theorem rk_image : rk (N.image F) = len (N.top • F) (N.bot.pow ι) / N.length := by
  rw [← excess_bot₂, image, N.exc_lax_eq_len_div_length (smul_le_pow ..), N.raise_bot]

theorem rk_image_sheaf {X : L.Sub ι} (a : N.Avoids (sheaf X)) (h : Bdl X) : rk (N.image (sheaf X)) = rk X := by
  have : N.top • sheaf X ⊓ N.bot.pow ι = N.bot • sheaf X := by
    rw [smul_sheaf a.top, smul_sheaf a.bot, inf_assoc, inf_of_le_right (pow_mono (κ := ι) N.lt.le)]
  rw [rk_image, ← len_self_inf, this, len_smul_left a.top a.bot N.sat_le, sat_sheaf h]
  exact mul_div_cancel_right₀ _ N.length_pos.ne'

theorem off_image (h : Sheaf.Apart A F) : N.Off F (N.image A) := fun ⟨t, _⟩ => by
  have := t.smul_left h
  rw [image, N.raise_lax]; apart

theorem mul_lax (a : N.Avoids F) (h : A ≤ N.top.pow κ) (p : Sheaf.Apart A F) : N.mul (N.lax A) F = N.lax (A ⊠ F) := by
  have := a.bot
  rw [mul, N.raise_lax_of_le h, sup_product p (by apart), ← N.raise_inj, N.raise_lax', N.raise_lax', sup_assoc,
    sup_of_le_right ((product_le_left (N.bot.pow κ) F).trans (pow_left _).le)]

theorem mul_image (a : N.Avoids F) (p : Sheaf.Apart A F) : N.mul (N.image A) F = N.image (A ⊠ F) := by
  rw [image, mul_lax a (smul_le_pow ..) (a.top.smul_left p), smul_product, image]

theorem top_mul : N.mul (⊤ : N.lin.Sub κ) F = (N.image F).right κ := by
  rw [mul, N.raise_top, ← Sheaf.smul_top, smul_product, top_product, Sheaf.smul_right, Lax.map_right, image]

theorem mul_mono (a : N.Avoids F) (y : N.Off F Y) (h : Z ≤ Y) : N.mul Z F ≤ N.mul Y F :=
  N.lax.mono (product_mono_left (y a) (N.raise_le_iff.2 h))

theorem mul_le_left : N.mul Y F ≤ Y.left ι := (N.lax.mono (product_le_left ..)).trans (by simp)

theorem mul_le_tens (a : N.Avoids F) : N.mul Y F ≤ Y.tens (N.image F) :=
  le_inf mul_le_left ((mul_mono a (Class.top _) le_top).trans top_mul.le)

private theorem product_le : N.raise Y ⊠ F ≤ N.top.pow (κ × ι) := (product_le_left ..).trans ((N.raise_left Y).ge.trans (N.raise_le _))

theorem mul_map (a : N.Avoids F) (y : N.Off F Y) (f : Mat ι μ) : N.mul Y (F.map f) = (N.mul Y F).map (f.right κ) := by
  rw [mul, product_map f (y a), N.lax_map _ (product_le (Y := Y) (F := F)), mul]

theorem map_mul (a : N.Avoids F) (y : N.Off F Y) (f : Mat κ μ) : N.mul (Y.map f) F = (N.mul Y F).map (f.left ι) := by
  have := y a
  conv_lhs => rw [← N.lax_raise Y, ← N.lax_map f (N.raise_le Y)]
  rw [mul_lax a (map_le_iff.2 ((N.raise_le Y).trans (pow_le_comap ..))) (by apart), map_product f this,
    N.lax_map _ (product_le (Y := Y) (F := F)), mul]

variable (N) in
/-- Predicate for torsion linear algebra used in `Places.Thin.Slice.Fills.le`, `Places.Thin.Slice.Fills.dist_le`. -/
def Fills (F : L.Sheaf ι) (r ε : ℝ) : Prop := ∀ X Y : L.Sheaf Unit, N.bot ≤ Y → Y ≤ X → X ≤ N.top → Sheaf.Apart X F → Sheaf.Apart Y F →
  |len (X • F) (Y.pow ι) - r * len X Y| ≤ ε * N.length

theorem Fills.dist_le (h : N.Fills F r ε) (a : N.Avoids F) : dist (rk (N.image F)) r ≤ ε := by
  have p := N.length_pos
  rw [Real.dist_eq, rk_image, div_sub' p.ne', abs_div, abs_of_pos p, div_le_iff₀ p, mul_comm _ r]
  exact h _ _ le_rfl N.lt.le le_rfl a.top a.bot

theorem Fills.le_unit (h : N.Fills F r ε) (a : N.Avoids F) {Y Z : N.lin.Sub Unit} (y : N.Off F Y) (z : N.Off F Z) (l : Z ≤ Y) :
    r * (rk Y - rk Z) ≤ exc (N.mul Y F) (Z.left ι) + ε := by
  have e : ((N.raise Z).left ι).reindex (.punitProd ι) = (N.raise Z).pow ι := by ext; simp
  have := N.exc_lax_eq_len_div_length (N.raise_le Y) Z
  rw [N.lax_raise, excess_of_ge₂ l] at this
  rw [this, mul, N.exc_lax_eq_len_div_length product_le, raise_left, ← len_reindex (.punitProd ι), ← smul_def, e, ← sub_le_iff_le_add', ← mul_div_assoc,
    ← sub_div, div_le_iff₀ N.length_pos]
  exact (abs_sub_le_iff.1 (h _ _ (by simpa using N.le_raise Z) (N.raise_le_iff.2 l) (by simpa using N.raise_le Y) (y a) (z a))).2

theorem Fills.le (h : N.Fills F r ε) (a : N.Avoids F) (y : N.Off F Y) (z : N.Off F Z) (l : Z ≤ Y) :
    r * (rk Y - rk Z) ≤ exc (N.mul Y F) (Z.left ι) + Nat.card κ * ε := by
  suffices ∀ s : Finset κ, (∀ x ∈ Y, ∀ k ∉ s, x k = 0) → r * (rk Y - rk Z) ≤ exc (N.mul Y F) (Z.left ι) + s.card * ε by
    have _ := Fintype.ofFinite κ; simpa using this .univ
  intro s o
  induction s using Finset.cons_induction generalizing Y Z with
  | empty =>
    obtain rfl : Y = ⊥ := bot_unique fun x m => funext fun k => o x m k (by simp)
    simp [bot_unique l]
  | cons k s _ ih =>
    let p : Mat κ Unit := .pull fun _ => k
    have h1 := ih (Y := Y ⊓ ker p) (Z := Z ⊓ ker p) (by in_class) (by in_class) (by gcongr) fun x m j n => by
      obtain rfl | e := eq_or_ne j k
      exacts [by simpa [p, funext_iff] using m.2, o x m.1 j (by simp [n, e])]
    have h2 := h.le_unit a (Y := Y.map p) (Z := Z.map p) (by in_class) (by in_class) (by gcongr)
    have e (Y : N.lin.Sub κ) : (Y ⊓ ker p).left ι = Y.left ι ⊓ ker (p.left ι) := by ext; simp [p, funext_iff, forall_and]
    have h3 := excess_mono₃ (le_inf (mul_mono a y inf_le_left) (mul_le_left.trans ((e Y).le.trans inf_le_right))) (e Z).ge
    have h4 := excess_mono₃ (map_mul a y p).le (show (Z.left ι).map (p.left ι) ≤ (Z.map p).left ι from
      map_le_iff.2 fun x m => mem_comap.2 (mem_left.2 fun i => ⟨_, mem_left.1 m i, by simp⟩))
    rw [← rk_exact p Y, ← rk_exact p Z, Finset.card_cons]; push_cast
    linarith [excess_ker_add_excess_map_le (p.left ι) (N.mul Y F) (Z.left ι)]

end Slice
end GaussianFoundations.Places.Thin
