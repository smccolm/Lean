-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CategoriesAndStructures.CategoryOfStructure.Monoidal
import GaussianModel.Foundations.Statement.Category

noncomputable section
namespace GaussianFoundations.Converse
open CategoryTheory Limits Statement Sheaf
open Shape (Map split)
variable {L : Lin} [World L] [Sheaves L] {s t u : Shape} {E F G : Obj L} (χ : Number L)

instance : Numbers (Obj L) where
  rank E := rnk.size E.top - rnk.size E.bot
  degree E := hgt.size E.bot - hgt.size E.top
  slopes E := total fun T => Law (E.bot.fib T) (E.top.fib T)

theorem rank_def (E : Obj L) : rank E = rnk.size E.top - rnk.size E.bot := rfl
theorem degree_def (E : Obj L) : degree E = hgt.size E.bot - hgt.size E.top := rfl

theorem size_split (R : Fam L u) (p : Map s u) (q : Map t u) (K : Fam L t) (i : ∀ z : Vec L u, pull p z = 0 → pull q z = 0 → z = 0)
    (h : ∀ y, y ∈ K ↔ ∃ z ∈ R, pull p z = 0 ∧ pull q z = y) : χ.size R = χ.size (R.map p) + χ.size K := by
  rw [← χ.size_exact p R, ← χ.size_exact q (R ⊓ _), show R ⊓ .comap p ⊥ ⊓ .comap q ⊥ = ⊥ from le_bot_iff.1 fun z => by simpa using fun _ => i z,
    show (R ⊓ .comap p ⊥).map q = K from SetLike.ext (by simp [h, Fam.mem_map, and_assoc])]
  simp [add_comm]

theorem eq_zero_of_pull (z : Vec L (s.sum t)) (a : pull .inl z = 0) (b : pull .inr z = 0) : z = 0 := by rw [← join_pull z, a, b, join_zero]

theorem size_range (f : E ⟶ F) : χ.size (range f) + χ.size (ker f) = χ.size E.top + χ.size F.bot := by
  rw [← (spans f).onto, ← map_graph, ← size_split χ _ .inl .inr _ eq_zero_of_pull, ← size_split χ _ .inr .inl _ fun z a b => eq_zero_of_pull z b a]
  · exact fun x => mem_ker.trans ⟨fun h => ⟨join x 0, by simpa⟩, fun ⟨z, m, a, b⟩ => by simpa [a, b] using m⟩
  · exact fun y => (f.null (zero_mem _)).symm.trans ⟨fun h => ⟨join 0 y, by simpa⟩, fun ⟨z, m, a, b⟩ => by simpa [a, b] using m⟩

@[simp] theorem ker_of_mono (f : E ⟶ F) [Mono f] : ker f = E.bot := (mono_iff.1 ‹_›).antisymm (le_ker f)

theorem size_modular (X Y : Fam L s) : rnk.size (X ⊔ Y) + rnk.size (X ⊓ Y) = rnk.size X + rnk.size Y ∧
    hgt.size (X ⊔ Y) + hgt.size (X ⊓ Y) = hgt.size X + hgt.size Y := by
  simp [Number.size_eq _ _ (le_refl s.bound), ← Finset.sum_add_distrib, ← mul_add, rk_sup_add_inf, height_sup_add_inf]

theorem size_prod (X : Fam L s) (Y : Fam L t) (B : ℕ → ℕ → ℝ) (h : ∀ T, χ.of ((X.prod Y).fib T) = ∑ d : Split T, B d.1.card d.2.card)
    (z : ∀ a b, X.fib (grade a) = ⊥ ∨ Y.fib (grade b) = ⊥ → B a b = 0) :
    χ.size (X.prod Y) = ∑ a ∈ .range s.bound, ∑ b ∈ .range t.bound, weight a * weight b * B a b := by
  simp only [Number.size, h]
  exact total_split B fun a b h => z a b (h.imp (fun h => X.fib_eq_bot (by simpa)) fun h => Y.fib_eq_bot (by simpa))

theorem rank_size_prod (X : Fam L s) (Y : Fam L t) : rnk.size (X.prod Y) = rnk.size X * rnk.size Y := by
  rw [size_prod rnk X Y fun a b => rnk.of (X.fib (grade a)) * rnk.of (Y.fib (grade b)), rnk.size_eq X le_rfl, rnk.size_eq Y le_rfl, Finset.sum_mul_sum]
  · congr! 2; ring
  · simp only [Number.of_grade]; simp [Fam.fib_prod, rk_product (X.apart Y _)]
  · rintro a b (h | h) <;> simp [h]

theorem hgt_size_prod (X : Fam L s) (Y : Fam L t) : hgt.size (X.prod Y) = hgt.size X * rnk.size Y + rnk.size X * hgt.size Y := by
  rw [size_prod hgt X Y fun a b => rnk.of (Y.fib (grade b)) * hgt.of (X.fib (grade a)) + rnk.of (X.fib (grade a)) * hgt.of (Y.fib (grade b))]
  · simp only [Number.size_eq _ X le_rfl, Number.size_eq _ Y le_rfl, Finset.sum_mul_sum, ← Finset.sum_add_distrib]; congr! 2; ring
  · simp only [Number.of_grade]; simp [Fam.fib_prod, height_product (X.apart Y _)]
  · rintro a b (h | h) <;> simp [h]

theorem numbers_tensor (h : E.bot.Saturated E.top) (F : Obj L) :
    rank (E.tensor F) = rank E * rank F ∧ degree (E.tensor F) = rank E * degree F + rank F * degree E := by
  have := size_modular (E.bot.prod F.top) (E.top.prod F.bot)
  rw [show E.bot.prod F.top ⊓ E.top.prod F.bot = E.bot.prod F.bot from le_antisymm (fun z m => h.flat F.le (Fam.mem_inf.1 m).2 (Fam.mem_inf.1 m).1)
    (le_inf (Fam.prod_mono le_rfl F.le) (Fam.prod_mono E.le le_rfl))] at this
  simp only [rank_def, degree_def, rank_size_prod, hgt_size_prod] at this ⊢; constructor <;> linarith

/-- `range Y.arrow`, as used in `Converse.rank_sub`, `Converse.sub_image`. -/
def sub (Y : Subobject E) : Fam L E.shape := range Y.arrow

theorem rank_sub (Y : Subobject E) : rank (Y : Obj L) = rnk.size (sub Y) - rnk.size E.bot := by
  rw [rank_def, sub, ← ker_of_mono Y.arrow]; linarith [size_range rnk Y.arrow]

theorem degree_sub (Y : Subobject E) : degree (Y : Obj L) = hgt.size E.bot - hgt.size (sub Y) := by
  rw [degree_def, sub, ← ker_of_mono Y.arrow]; linarith [size_range hgt Y.arrow]

theorem sub_le_iff {X Y : Subobject E} : sub X ≤ sub Y ↔ X ≤ Y :=
  ⟨fun l => (exists_lift (ker_of_mono _).le l).elim Subobject.le_of_comm, fun l => by rw [sub, ← Subobject.ofLE_arrow l]; exact range_comp_le _ _⟩

theorem sub_image (f : F ⟶ E) : sub (imageSubobject f) = range f := by
  rw [sub, ← range_epi_comp (factorThruImageSubobject f), imageSubobject_arrow_comp]

theorem exists_subobject {X} (a : E.bot ≤ X) (b : X ≤ E.top) : ∃ Y : Subobject E, sub Y = X :=
  let ⟨_, k, _, e⟩ := exists_sub_of_le a b; ⟨_, (sub_image k).trans e⟩

/-- Construction for ranks degrees torsion used in `Converse.le_torsion`, `Converse.rank_eq_zero`. -/
def torsion (E : Obj L) : Fam L E.shape := E.top ⊓ ⟨fun T => sheaf (sat (E.bot.fib T)), fun h => by simp [E.bot.fib_move h, sheaf_reindex]⟩

theorem le_torsion (E : Obj L) : E.bot ≤ torsion E := le_inf E.le (Fam.le_iff.2 fun _ => le_sheaf_sat _)

theorem size_eq_iff {X Y : Fam L s} (l : X ≤ Y) : rnk.size Y = rnk.size X ↔ ∀ T, sat (Y.fib T) ≤ sat (X.fib T) :=
  have m T := rk_mono (sat.mono (Fam.le_iff.1 l T))
  ⟨fun e T => (sat_eq_of_rk_le (Fam.le_iff.1 l T) (rnk.le_of_size_le m e.le T)).ge,
    fun h => (rnk.size_mono fun T => rk_mono (h T)).antisymm (rnk.size_mono m)⟩

theorem rank_eq_zero (Y : Subobject E) : rank (Y : Obj L) = 0 ↔ sub Y ≤ torsion E := by
  rw [rank_sub, sub_eq_zero, sub, size_eq_iff (le_range _), torsion, le_inf_iff, and_iff_right (range_le _), Fam.le_iff]; simp [le_sheaf_iff]

theorem length_pos (r : rank E = 0) (n : ¬IsZero E) : 0 < degree E := by
  have s := (size_eq_iff E.le).1 (sub_eq_zero.1 r)
  have l := Fam.le_iff.1 E.le
  contrapose! n
  exact (IsZero.iff_id_eq_zero _).2 <| eq_zero_iff.2 <| (range_le _).trans <| Fam.le_iff.2 fun T =>
    (eq_of_le (l T) (s T) (hgt.le_of_size_le (fun T => height_anti (l T) (s T)) (sub_nonpos.1 n) T)).ge

theorem bundle_iff : IsBundle E ↔ E.bot.Saturated E.top := by
  have b : sub (⊥ : Subobject E) = E.bot := (eq_zero_iff.1 Subobject.bot_arrow).antisymm (le_range _)
  obtain ⟨Y, e⟩ := exists_subobject (le_torsion E) inf_le_left
  simp only [IsBundle, rank_eq_zero, ← le_bot_iff, ← sub_le_iff, b]
  exact ⟨fun h T => congrArg (·.fib T) ((e ▸ h Y e.le).antisymm (le_torsion E)), fun h Y l => l.trans (Fam.ext_fib (X := torsion E) (Y := E.bot) h).le⟩

theorem fib_tensor (E F : Obj L) (T) : (E.tensor F).bot.fib T =
    (Lin.Sub.sigma fun d : Split T => E.bot.fib d.1 ⊠ F.top.fib d.2 ⊔ E.top.fib d.1 ⊠ F.bot.fib d.2).reindex split := by
  rw [Lin.Sub.sigma_sup, Lin.Sub.reindex_sup]; rfl

theorem saturated_tensor (h : E.bot.Saturated E.top) (k : F.bot.Saturated F.top) : (E.tensor F).bot.Saturated (E.tensor F).top := fun T => by
  rw [fib_tensor, Fam.fib_prod, Lax.map_reindex, sheaf_reindex _ (isBundle_sat _), Lax.map_sigma, sheaf_sigma fun _ => isBundle_sat _,
    ← Lin.Sub.reindex_inf, ← Lin.Sub.sigma_inf]
  congr 2; ext1 d
  exact saturated_quotProduct (Fam.lies ..) (Fam.lies ..) (Fam.lies_compl _ d) (Fam.lies_compl _ d) (h _) (k _)

end GaussianFoundations.Converse
