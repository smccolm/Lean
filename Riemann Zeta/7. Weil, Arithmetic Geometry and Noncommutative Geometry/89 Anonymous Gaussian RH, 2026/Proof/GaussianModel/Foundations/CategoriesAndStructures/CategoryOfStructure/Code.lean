-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CategoriesAndStructures.CategoryOfStructure.Axioms
import GaussianModel.Foundations.CategoriesAndStructures.Defs
import GaussianModel.Foundations.CategoriesAndStructures.Ideals
import GaussianModel.Foundations.Sheaves.Reduction.TorsionSheaves

noncomputable section
namespace GaussianFoundations.Converse
open CategoryTheory Limits MonoidalCategory Statement Sheaf
variable {L : Lin} [World L] [Sheaves L] {s t : Shape} {P : Type} {V V' : L.Div}

/-- Construction for code used in `Converse.subobject`. -/
def subIso : Subobject (free L s) ≃o Fam L s :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff sub fun _ _ => sub_le_iff) fun _ => exists_subobject (E := free L s) bot_le le_top

/-- `subIso.symm X`, as used in `Converse.sub_subobject`, `Converse.twists`. -/
def subobject (X : Fam L s) : Subobject (free L s) := subIso.symm X

@[simp] theorem sub_subobject (X : Fam L s) : sub (subobject X) = X := subIso.apply_symm_apply X
theorem sub_sup (X Y : Subobject (free L s)) : sub (X ⊔ Y) = sub X ⊔ sub Y := (subIso (L := L) (s := s)).map_sup X Y
theorem sub_inf (X Y : Subobject (free L s)) : sub (X ⊓ Y) = sub X ⊓ sub Y := (subIso (L := L) (s := s)).map_inf X Y
theorem sub_top : sub (⊤ : Subobject (free L s)) = ⊤ := (subIso (L := L) (s := s)).map_top

theorem sub_twist (I : Subobject (free L .unit)) (Y : Subobject (free L s)) : sub (twist I Y) = ((sub I).prod (sub Y)).map .unit := by
  have h := (spans I.arrow).mul (spans Y.arrow)
  refine (sub_image _).trans ((Spans.range_eq (f := mul I.arrow Y.arrow ≫ (unitor _).hom) (q := .comp (.prod .inr .inr) .unit)
    ⟨fun z m => ⟨_, h.rel z m, unitor_selects _ _ (Arrow.mem _ (h.rel z m)).2⟩, h.onto⟩).trans ?_)
  rw [sub, sub, ← map_graph, ← map_graph, ← Fam.map_prod, sup_bot_eq]; exact SetLike.ext (by simp [Fam.mem_map])

/-- Construction for code used in `Converse.tw_add`, `Converse.tw_zero`. -/
def tw (s : Shape) (V : L.Div) : Fam L s := ⟨fun _ => (ideal V).pow _, by simp⟩

theorem tw_zero : tw s (0 : L.Div) = ⊤ := Fam.ext_fib (by simp [tw])

theorem tw_add (h : 0 ≤ V) (k : 0 ≤ V') : ((tw .unit V).prod (tw s V')).map .unit = tw s (V + V') := by
  rw [← Fam.map_unit (X := tw s (V + V'))]; congr 1
  refine Fam.ext_fib fun T => ?_
  rw [Fam.fib_prod, Fam.fib_prod]; congr 2; ext1 d
  simp only [tw, Fam.fib_top, ← Sheaf.smul_top, ideal_add h k, mul_smul, smul_product]; simp only [product_smul]

/-- Construction for code used in `Converse.distance_eq`. -/
def twists (δ : PrimeDivisors L P) : Twists (Obj L) P :=
  have n p {Δ : ℝ} (h : 0 < Δ) : 0 ≤ Δ • δ.div p := fun q => mul_nonneg h.le (δ.div_nonneg p q)
  { O p Δ := subobject (tw .unit (Δ • δ.div p))
    length p Δ h := by
      let Y := subobject (tw .unit (Δ • δ.div p))
      have e : (ShortComplex.mk _ _ (cokernel.condition Y.arrow)).ShortExact := { exact := ShortComplex.exact_cokernel _ }
      refine ⟨(sub_eq_of_eq_add' (Rules.rank_add e)).symm.trans ?_, (sub_eq_of_eq_add' (Rules.degree_add e)).symm.trans ?_⟩
      · rw [rank_sub Y, sub_subobject]; simp [rank_def, size_unit, tw]
      · rw [degree_sub Y, sub_subobject]; simp [degree_def, size_unit, tw, height_ideal (n p h), δ.divisorDegree_div, -Shape.supp]
    add p _ _ h k := subIso.injective <| (sub_twist _ _).trans <| by
      rw [sub_subobject, sub_subobject, tw_add (n p h) (n p k), ← add_smul]; exact (sub_subobject _).symm
    sup {p q Δ Δ'} e h k := subIso.injective <| (sub_sup _ _).trans <| .trans (Fam.ext_fib fun T => by
      have : Δ • δ.div p ⊓ Δ' • δ.div q = 0 := Subtype.ext <| funext fun x => by
        have : min ((δ.div p).1 x) ((δ.div q).1 x) = 0 := congrArg (·.1 x) (δ.div_inf e)
        change min (Δ * _) (Δ' * _) = 0
        obtain e | e := min_eq_iff.1 this <;> simp_all
      simp [tw, ← Lin.Sub.pow_sup, ← ideal_inf (n p h) (n q k), this]) sub_top.symm }

variable {b : Block} {X Y : Subobject (free L .block)} {A B : L.Sub Unit}

theorem at_sup (X Y : Fam L .block) : (X ⊔ Y).at b = X.at b ⊔ Y.at b := Lin.Sub.reindex_sup ..
theorem at_inf (X Y : Fam L .block) : (X ⊓ Y).at b = X.at b ⊓ Y.at b := rfl

theorem distance_eq (δ : PrimeDivisors L P) (hA : Bdl A) (hB : Bdl B) (x : (sub X).at b = sheaf A) (y : (sub Y).at b = sheaf B) :
    distance X Y = dist A B ∧ ∀ p {Δ}, 0 < Δ → (twists δ).distance p Δ X Y = distAt (Δ • δ.div p) A B := by
  refine ⟨?_, fun p Δ h => ?_⟩
  · simp [distance, rank_sub, size_block _ b, sub_sup, sub_inf, at_sup, at_inf, x, y, hA, hB, dist_eq_rk]
  have n : 0 ≤ Δ • δ.div p := fun q => mul_nonneg h.le (δ.div_nonneg p q)
  have t : (sub (twist ((twists δ).O p Δ) (⊤ : Subobject (free L .block)))).at b = ideal (Δ • δ.div p) := by
    refine (congrArg (Fam.at · b) (sub_twist (subobject _) _)).trans ?_
    rw [sub_subobject, sub_top, ← tw_zero, tw_add n le_rfl]; simp [Fam.at, tw]
  rw [distAt, lenAt_eq_len n _ (Bdl.prod hA hB), sheaf_prod hA hB, ← Lin.Sub.sup_eq_map]
  have e {A : L.Sub Unit} (a : Bdl A) := height_inf_ideal n a
  simp only [Twists.distance, degree_sub, size_block _ b, sub_sup, sub_inf, at_sup, at_inf, x, y, t, len, of_eq_height, Lin.Sub.pow_unit, map_smul,
    δ.divisorDegree_div, smul_eq_mul, mul_one] at e ⊢
  generalize ideal (Δ • δ.div p) = I at e
  have := height_sup_add_inf (sheaf A ⊔ I) (sheaf B ⊔ I)
  rw [← sup_sup_distrib_right] at this ⊢
  field_simp; linarith [e hA, e hB, height_sheaf hA, height_sheaf hB, height_sup_add_inf (sheaf A) I, height_sup_add_inf (sheaf B) I]

theorem exists_code {Z : Flow} {π : Primes Z} (c : Code L π) : ∃ (τ : Twists (Obj L) π.P) (W : Obj L) (A : Z → Subobject W),
    IsCode π τ A ∧ (c.Lipschitz → IsLipschitz π τ A) ∧ (c.Faithful → IsFaithful A) := by
  obtain ⟨S, s, o⟩ := exists_on_of_continuous c.uniformContinuous.continuous
  obtain ⟨b, l⟩ := exists_block s
  have ex z : ∃ X : Subobject (free L .block), (sub X).at b = sheaf (c.A z) :=
    (exists_at (lies_sheaf (On.mono (o z) l))).elim fun X e => ⟨subobject X, by rwa [sub_subobject]⟩
  choose A e using ex
  have k z z' := distance_eq c.toPrimeDivisors (c.bdl z) (c.bdl z') (e z) (e z')
  have inj {z z'} (h : A z = A z') : c.A z = c.A z' := (sheaf_inj (c.bdl z) (c.bdl z')).1 (by rw [← e, ← e, h])
  have d {a : ℝ} (pos : 0 < a) p z z' := (k z' z).2 p (mul_pos (mul_pos pos (Z.exp_pos z)) (π.pos_pos p))
  refine ⟨twists c.toPrimeDivisors, _, A, ⟨isConstant (by simp [size_block _ b, Fam.at]), by simp [rank_def, size_block _ b, Fam.at],
    fun z => ?_, ?_, ?_, fun ε p => (c.congruent ε p).imp fun a k => by simpa only [d k.1] using k, c.exists_ne.imp fun _ => .imp fun _ => mt inj⟩,
    .imp fun _ k a p => by simpa only [d p] using k a p, fun k u p e => k u p fun z => inj (e z)⟩
  · refine (Bridge.isQuot_ofSubobject_cokernel _).bundle_iff.2 ⟨le_top, Bridge.auxiliaryTransform.surjective.forall.2 fun Y l _ => ?_⟩
    have l : (sub (A z)).at b ≤ (sub Y).at b := Lin.Sub.reindex_mono (Fam.le_iff.1 (sub_le_iff.2 (Bridge.auxiliaryTransform.le_iff_le.1 l)) _)
    simp only [Bridge.size_ofSubobject, rank_sub, degree_sub, size_block _ b, sub_left_inj]
    intro r
    rw [l.antisymm (e z ▸ le_sheaf (c.bdl z) (by rw [← sat_eq_of_rk_le l r.le, e, sat_sheaf (c.bdl z)]))]
  · simpa only [(k _ _).1] using Metric.uniformContinuous_iff.1 c.uniformContinuous
  · simpa [Statement.height, degree_sub, size_block _ b (sub (A _)), e, c.bdl] using c.ht_le

end GaussianFoundations.Converse
