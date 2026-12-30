import GaussianModel.Foundations.MovingDivisors.Defs
import GaussianModel.Foundations.RiemannRoch.Basic

noncomputable section
namespace GaussianFoundations.Curve
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι κ α : Type} {β : Type*} [Finite ι] [Finite κ] [Finite α]
  {c : Curve L Z} {P Q : Class L} {F F' : c.Point → L.Sheaf ι} {G : c.Point → L.Sheaf κ} {S T : Set Site}

namespace MovingIn

theorem congr : c.MovingIn P F → (∀ᶠ y in c.generic, F' y = F y) → c.MovingIn P F' :=
  fun ⟨κ, _, f, Y, B, r, b, p, e⟩ h => ⟨κ, _, f, Y, B, r, b, p, EventuallyEq.trans h e⟩

theorem of_eq (h : c.MovingIn P F) (e : ∀ y, F' y = F y) : c.MovingIn P F' := h.congr (.of_forall e)

theorem mono : c.MovingIn P F → P ≤ Q → c.MovingIn Q F := fun ⟨κ, _, f, Y, B, r, b, p, e⟩ l => ⟨κ, _, f, Y, B, r, b, l p, e⟩

theorem const {F : L.Sheaf ι} : c.CurveSheaves F → c.MovingIn P fun _ => F :=
  fun ⟨κ, _, Y, f, r, b, e⟩ => ⟨κ, _, f, Y, ⊤, r, b, P.top, by simp [e]⟩

theorem value {B : L.Sub ι} (h : P B) : c.MovingIn P fun y => sheaf (y B) := ⟨ι, ‹_›, 1, ⊤, B, by simp [h]⟩

theorem map : c.MovingIn P F → ∀ g : Mat ι κ, c.MovingIn P fun y => (F y).map g :=
  fun ⟨μ, _, f, Y, B, r, b, p, e⟩ g => ⟨μ, _, g.comp f, Y, B, r, b, p, e.mono fun y e => by simp only [e, Lin.Sub.map_map]⟩

theorem auxiliaryTransform : c.MovingIn P F → ∀ᶠ y in c.generic, c.CurveSheaves (F y) := fun ⟨_, _, _, _, B, r, _, _, e⟩ =>
  e.mono fun y e => e ▸ c.CurveSheaves.map (c.C.sheaves_sheaf (c.Reg.inf r (c.C.regular_const (y.const B))))

theorem exists_lies : c.MovingIn P F → ∃ S : Set Site, S.Countable ∧ ∀ᶠ y in c.generic, Lies S (F y) := fun ⟨_, _, _, Y, B, _, _, _, e⟩ =>
  (Site.exists_large ((eventually_on Y).and (eventually_on B))).imp fun S ⟨n, o, o'⟩ =>
    ⟨n, e.mono fun y e => e ▸ (Lies S).map (lies_sheaf ((On S).inf o (y.on o')))⟩

theorem exists_lies_family [Countable β] {F : β → c.Point → L.Sheaf ι} (h : ∀ b, c.MovingIn P (F b)) :
    ∃ S : Set Site, S.Countable ∧ ∀ᶠ y in c.generic, ∀ b, Lies S (F b y) := by
  choose S n l using fun b => (h b).exists_lies
  exact ⟨⋃ b, S b, Set.countable_iUnion n, eventually_countable_forall.2 fun b => (l b).mono fun _ l => Lies.mono l (Set.subset_iUnion S b)⟩

theorem inf_ker : c.MovingIn P F → ∀ g : Mat ι κ, c.MovingIn P fun y => F y ⊓ Lin.Sub.ker g :=
  fun ⟨μ, _, f, Y, B, r, b, p, e⟩ g => ⟨μ, ‹_›, f, Y ⊓ Lin.Sub.ker (g.comp f), B, by in_class, by in_class, p, e.mono fun y e => by
    beta_reduce
    rw [e, inf_right_comm, sheaf_inf (Bdl.inf b (y.isBundle_point_apply B)) (by in_class), sheaf_ker, ← map_inf_comap, Lin.Sub.comap_comap]⟩

variable [i : c.IsSubfield P]

theorem alg (h : c.MovingIn P F) : c.MovingIn c.Alg F := h.mono i.alg

theorem prod : c.MovingIn P F → c.MovingIn P G → c.MovingIn P fun y => (F y).prod (G y) := by
  rintro ⟨μ, _, f, Y, B, r, b, p, e⟩ ⟨μ', _, f', Y', B', r', b', p', e'⟩
  refine ⟨_, inferInstance, f.prod f', Y.prod Y', B.prod B', by in_class, by in_class, by in_class, ?_⟩
  filter_upwards [e, e', c.eventually_dom (i.alg p), c.eventually_dom (i.alg p')] with y e e' d d'
  rw [e, e', Lin.Sub.prod_map, y.emb.map_prod d d', ← Lin.Sub.prod_inf, sheaf_prod (Bdl.inf b (y.isBundle_point_apply B)) (Bdl.inf b' (y.isBundle_point_apply B'))]

theorem fibre (h : c.MovingIn P F) (h' : c.MovingIn P G) (g : Mat ι κ) : c.MovingIn P fun y => F y ⊓ (G y).comap g :=
  (((h.prod h').inf_ker (.snd - g.comp .fst)).map .fst).of_eq fun y => by
    ext x
    refine ⟨fun h => ⟨Sum.elim x (g.app x), by simpa using h, by simp⟩, ?_⟩
    rintro ⟨x, h, rfl⟩; simp [sub_eq_zero] at h ⊢; exact h.2 ▸ h.1

theorem inf (h : c.MovingIn P F) (h' : c.MovingIn P F') : c.MovingIn P fun y => F y ⊓ F' y := by simpa using h.fibre h' 1
theorem sup (h : c.MovingIn P F) (h' : c.MovingIn P F') : c.MovingIn P fun y => F y ⊔ F' y :=
  ((h.prod h').map _).of_eq fun _ => Lin.Sub.sup_eq_map ..
theorem comap (h : c.MovingIn P F) (g : Mat κ ι) : c.MovingIn P fun y => (F y).comap g := by simpa using (const c.CurveSheaves.top).fibre h g

theorem finsetInf {s : Finset β} {F : β → c.Point → L.Sheaf ι} (h : ∀ b ∈ s, c.MovingIn P (F b)) : c.MovingIn P fun y => s.inf (F · y) :=
  (Finset.inf_induction (p := c.MovingIn P) (const c.CurveSheaves.top) (fun _ h _ h' => h.inf h') h).of_eq fun _ => (Finset.inf_apply ..).symm

theorem finsetSup {s : Finset β} {F : β → c.Point → L.Sheaf ι} (h : ∀ b ∈ s, c.MovingIn P (F b)) : c.MovingIn P fun y => s.sup (F · y) :=
  (Finset.sup_induction (p := c.MovingIn P) (const c.CurveSheaves.bot) (fun _ h _ h' => h.sup h') h).of_eq fun _ => (Finset.sup_apply ..).symm

theorem inter {F : α → c.Point → L.Sheaf ι} (h : ∀ a, c.MovingIn P (F a)) : c.MovingIn P fun y => Lin.Sub.inter (F · y) :=
  finsetInf fun a _ => h a
theorem pi {F : α → c.Point → L.Sheaf ι} (h : ∀ a, c.MovingIn P (F a)) : c.MovingIn P fun y => Lin.Sub.pi (F · y) := inter fun a => (h a).comap _
theorem reindex (h : c.MovingIn P F) (e : ι ≃ κ) : c.MovingIn P fun y => (F y).reindex e := h.comap _
theorem left (h : c.MovingIn P F) : c.MovingIn P fun y => (F y).left κ := inter fun _ => h.comap _
theorem right (h : c.MovingIn P F) : c.MovingIn P fun y => (F y).right κ := inter fun _ => h.comap _
theorem pow {I : c.Point → L.Sheaf Unit} (h : c.MovingIn P I) : c.MovingIn P fun y => (I y).pow κ := inter fun _ => h.comap _
theorem tens (h : c.MovingIn P F) (h' : c.MovingIn P G) : c.MovingIn P fun y => (F y).tens (G y) := h.left.inf h'.right

protected theorem sorted {F : ℕ → c.Point → L.Sheaf ι} (h : ∀ n, c.MovingIn P (F n)) (m k) : c.MovingIn P fun y => sorted (F · y) m k :=
  (sorted_induction (c.MovingIn P) (const c.CurveSheaves.top) (const c.CurveSheaves.bot) sup inf (fun n _ => h n) k).of_eq fun y =>
    (map_sorted (fun F : c.Point → L.Sheaf ι => F y) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) F m k).symm

protected theorem move : c.MovingIn P F → ∀ g, c.MovingIn P fun y => move g (F y) := fun ⟨μ, _, f, Y, B, r, b, p, e⟩ g =>
  ⟨μ, _, f, perm g Y, perm g B, c.C.regular_perm g r, Invariant.bdl_perm g b, i.copious.perm g p, e.mono fun y e => by simp [e]⟩

theorem exists_off (h : c.MovingIn P F) (n : S.Countable) (l : ∀ᶠ y in c.generic, Lies Sᶜ (F y)) :
    ∃ (κ : Type) (_ : Finite κ) (f : Mat κ ι) (Y B : L.Sub κ), c.Reg Y ∧ Bdl Y ∧ P B ∧ On Sᶜ Y ∧ On Sᶜ B ∧
      ∀ᶠ y in c.generic, F y = (sheaf (Y ⊓ y B)).map f := by
  obtain ⟨μ, _, f, Y, B, r, b, p, e⟩ := h
  obtain ⟨T, t, o, o'⟩ := Site.exists_large ((eventually_on Y).and (eventually_on B))
  obtain ⟨g, fix, d⟩ := GaussianFoundations.exists_copy (S := T \ S) (t.mono Set.sdiff_subset) n n Set.disjoint_sdiff_left
  have off : g '' T ⊆ Sᶜ := by
    rintro _ ⟨s, m, rfl⟩
    by_cases h : s ∈ S
    · exact d.notMem_of_mem_right ⟨s, h, rfl⟩
    · rwa [fix s ⟨m, h⟩]
  refine ⟨μ, _, f, perm g Y, perm g B, c.C.regular_perm g r, Invariant.bdl_perm g b, i.copious.perm g p, On.mono (On.image o g) off,
    On.mono (On.image o' g) off, ?_⟩
  filter_upwards [e, l] with y e l
  have : Lies T (F y) := e ▸ (Lies T).map (lies_sheaf ((On T).inf o (y.on o')))
  rw [← Lies.fixed (Lies.inter this l) fix, e]; simp

protected theorem product (h : c.MovingIn P F) (h' : c.MovingIn P G) (l : ∀ᶠ y in c.generic, Lies S (F y))
    (l' : ∀ᶠ y in c.generic, Lies Sᶜ (G y)) : c.MovingIn P fun y => F y ⊠ G y := by
  obtain ⟨T, t, k⟩ := h'.exists_lies
  obtain ⟨μ, _, f, Y, B, r, b, p, o, u, e⟩ := h.exists_off (S := T \ S) (t.mono Set.sdiff_subset)
    (l.mono fun _ l => Lies.compl l Set.disjoint_sdiff_left)
  obtain ⟨R, n, o₁, u₁⟩ := Site.exists_large ((eventually_on Y).and (eventually_on B))
  obtain ⟨μ', _, f', Y', B', r', b', p', o', u', e'⟩ := h'.exists_off (S := R \ (T \ S)) (n.mono Set.sdiff_subset)
    ((k.and l').mono fun _ l => Lies.compl (Lies.inter l.1 l.2) Set.disjoint_sdiff_left)
  refine ⟨_, inferInstance, f.tens f', Y.tens Y', B.tens B', by in_class, by in_class, by in_class, ?_⟩
  filter_upwards [e, e', c.eventually_dom (i.alg p), c.eventually_dom (i.alg p')] with y e e' d d'
  have a : Sheaf.Apart (sheaf (Y ⊓ y B)) (sheaf (Y' ⊓ y B')) :=
    ⟨_, lies_sheaf ((On _).inf (On.inter o₁ o) (y.on (On.inter u₁ u))), lies_sheaf ((On _).inf o' (y.on u'))⟩
  rw [e, e', y.emb.map_tens d d', ← tens_inf, sheaf_tens (Bdl.inf b (y.isBundle_point_apply B)) (Bdl.inf b' (y.isBundle_point_apply B')), ← sheaf_product a, map_product_map f f' a]

theorem smul {I : c.Point → L.Sheaf Unit} (h : c.MovingIn P I) (h' : c.MovingIn P G) (l : ∀ᶠ y in c.generic, Lies S (I y))
    (l' : ∀ᶠ y in c.generic, Lies Sᶜ (G y)) : c.MovingIn P fun y => I y • G y := (h.product h' l l').reindex _

theorem mul {I I' : c.Point → L.Sheaf Unit} (h : c.MovingIn P I) (h' : c.MovingIn P I') (l : ∀ᶠ y in c.generic, Lies S (I y))
    (l' : ∀ᶠ y in c.generic, Lies Sᶜ (I' y)) : c.MovingIn P fun y => I y * I' y := h.smul h' l l'

protected theorem words {I : ℕ → c.Point → L.Sheaf Unit} {S : ℕ → Set Site} {m} (h : ∀ n < m, c.MovingIn P (I n))
    (l : ∀ n < m, ∀ᶠ y in c.generic, Lies (S n) (I n y)) (d : ∀ j < m, ∀ i < j, Disjoint (S i) (S j)) (k) :
    c.MovingIn P fun y => words (I · y) m k := by
  suffices ∀ n ≤ m, ∀ k, c.MovingIn P (fun y => words (I · y) n k) ∧ ∀ j < m, n ≤ j → ∀ᶠ y in c.generic, Lies (S j)ᶜ (words (I · y) n k) from
    (this m le_rfl k).1
  intro n
  induction n with
  | zero => rintro _ (_ | k); exacts [⟨const c.CurveSheaves.top, by simp [words]⟩, ⟨const c.CurveSheaves.bot, by simp [words]⟩]
  | succ n ih =>
    rintro s (_ | k)
    · exact ⟨const c.CurveSheaves.top, by simp [words]⟩
    specialize ih (by omega)
    refine ⟨(ih _).1.sup ((ih k).1.mul (h n s) ((ih k).2 n s le_rfl) (by simpa using l n s)), fun j a b => ?_⟩
    filter_upwards [(ih k).2 j a (by omega), (ih (k + 1)).2 j a (by omega), l n s] with y h h' l
    exact (Lies _).sup h' (Lies.mul h (Lies.compl l (d j a n b).symm))

end MovingIn

theorem _root_.GaussianFoundations.Sheaf.TendsTo.copy {I : ℕ → L.Sheaf Unit} {J} (h : TendsTo I J) (g) : TendsTo (fun n => move g (I n)) J :=
  ⟨h.1, h.2, by simpa [Places.sheafCorank] using h.3, by simpa using h.4, by simpa using h.5⟩

namespace MovingDivIn
variable {J J' : c.Point → L.Place → ℝ}

theorem congr : c.MovingDivIn P J → (∀ᶠ y in c.generic, J' y =ᵐ[volume] J y) → c.MovingDivIn P J' := fun ⟨I, m, t⟩ e =>
  ⟨I, m, (t.and e).mono fun _ ⟨t, e⟩ =>
    ⟨t.1.congr e.symm, t.2.trans_eq e.symm, t.3, by simpa only [lenMod_congr e] using t.4, integral_congr_ae e ▸ t.5⟩⟩

theorem mono : c.MovingDivIn P J → P ≤ Q → c.MovingDivIn Q J := fun ⟨I, m, t⟩ l => ⟨I, fun n => (m n).mono l, t⟩

theorem const {J} : c.Regular J → c.MovingDivIn P fun _ => J := fun ⟨_, s, t⟩ => ⟨_, fun n => .const (s n), .of_forall fun _ => t⟩

theorem regular : c.MovingDivIn P J → ∀ᶠ y in c.generic, c.Regular (J y) := fun ⟨_, m, t⟩ =>
  ((eventually_countable_forall.2 fun n => (m n).auxiliaryTransform).and t).mono fun _ h => ⟨_, h⟩

variable [c.IsSubfield P] [RegularDivisors L]

theorem sup : c.MovingDivIn P J → c.MovingDivIn P J' → c.MovingDivIn P fun y => J y ⊔ J' y := fun ⟨_, m, t⟩ ⟨_, m', t'⟩ =>
  ⟨_, fun n => (m n).inf (m' n), (t.and t').mono fun _ h => h.1.inf h.2⟩

theorem inf : c.MovingDivIn P J → c.MovingDivIn P J' → c.MovingDivIn P fun y => J y ⊓ J' y := fun ⟨_, m, t⟩ ⟨_, m', t'⟩ =>
  ⟨_, fun n => (m n).sup (m' n), (t.and t').mono fun _ h => h.1.sup h.2⟩

theorem add : c.MovingDivIn P J → c.MovingDivIn P J' → c.MovingDivIn P fun y => J y + J' y := by
  rintro ⟨I, m, t⟩ ⟨I', m', t'⟩
  obtain ⟨S, s, l⟩ := MovingIn.exists_lies_family m
  obtain ⟨S', s', l'⟩ := MovingIn.exists_lies_family m'
  obtain ⟨g, d⟩ := Site.exists_disjoint s' s
  have k := l'.mono fun _ l n => Lies.compl (Lies.image (l n) g) d
  refine ⟨_, fun n => (m n).mul ((m' n).move g) (l.mono fun _ l => l n) (k.mono fun _ l => l n), ?_⟩
  filter_upwards [t, t', l, k] with y t t' l k using t.mul (t'.copy g) fun n => ⟨S, l n, k n⟩

end MovingDivIn
end GaussianFoundations.Curve
