-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.FirstLimit.DirectSums
import GaussianModel.Foundations.Categories.RescaledCodes.Lengths

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Limits MonoidalCategory Filter Topology Function Statement Bridge
variable {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] {ξ : ℕ → ℝ}

theorem exists_termwise_lift {P : ObjectProperty (∀ n, C n)} {E F G : P.FullSubcategory} {f : E ⟶ F} {g : G ⟶ F} (m : ∀ n, Mono (f.hom n))
    (l : ∀ n, (im fun _ : Unit => g.hom n) ≤ im fun _ => f.hom n) : ∃ u, u ≫ f = g := by
  choose u e using fun n => exists_lift (ev_unit_inj (f.hom n)) (l n)
  exact ⟨ObjectProperty.homMk u, ObjectProperty.hom_ext _ (funext fun n => congrFun (e n) ())⟩

variable [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)] [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)]
  {I : ∀ n, UnitSubobject (C n)} {E F : TameSeq C ξ} {X : ∀ n, SumSubobject (F.obj n) Unit}

/-- Predicate for bounded colength used in `Cat.Shallow.tame`, `Cat.Shallow.exists_mono`. -/
def Shallow (ξ : ℕ → ℝ) (I : ∀ n, UnitSubobject (C n)) : Prop := (∀ n, rnk (I n) = 1) ∧ ∃ c, ∀ᶠ n in hyperfilter ℕ, c ≤ dgr (I n) / (ξ n).exp

theorem Shallow.tame (h : Shallow ξ I) {X : ∀ n, Subobject (F.obj n)} (l : ∀ n, act (I n) ⊤ ≤ auxiliaryTransform (X n)) : IsTame C ξ fun n => X n := by
  obtain ⟨⟨r, c, hc⟩, b, ⟨s, hs⟩, tame⟩ := And.intro h F.2
  have b' n := (isQuot_coe (X n)).bundle_iff.2 (sat_bot (b n) _)
  have full n (Y : SumSubobject (F.obj n) Unit) : rnk Y ≤ rnk (auxiliaryTransform (X n)) := (subobjectRank_mono le_top).trans (by simpa only [subobjectRank_act (b n), r, one_mul] using subobjectRank_mono (l n))
  refine ⟨b', ⟨s, hs.mono fun n => le_trans (by simpa using subobjectRank_mono (le_top (a := auxiliaryTransform (X n))))⟩, fun ε e => ?_⟩
  obtain ⟨a, ha⟩ := tame ε e
  refine ⟨a - c, (ha.and hc).mono fun n ⟨ha, hc⟩ => le_trans (add_le_add ?_ ?_) ha⟩ <;> rw [le_div_iff₀ (ξ n).exp_pos] at hc
  · obtain ⟨Y, -, -, e⟩ := (isQuot_coe (X n)).exists_h₀ (b' n) (-(a * (ξ n).exp))
    exact (h₀_mono (b' n) (by linarith [dgr_nonpos_of_isConstant Spectator.unit.const (I n)])).trans (e.trans_le ((isQuot_top _).le_h₀ (b n) _ bot_le le_top))
  refine (h₁_anti (b' n) (a := a * (ξ n).exp - dgr (I n)) (by linarith)).trans ?_
  obtain ⟨Y, -, le, e⟩ := (isQuot_coe (X n)).exists_h₀ (b' n) (a * (ξ n).exp - dgr (I n))
  obtain ⟨Y', le', rk, sat⟩ := exists_sat (le_top (a := Y))
  have one := degree_sup_le_of_sat (b n) (r n) sat (l n) ⊤
  have two := (isQuot_top _).le_h₀ (Y := Y') (b n) (a * (ξ n).exp) bot_le le_top
  rw [h₁_eq (b' n), h₁_eq (b n), e, ← size_ofSubobject degree, ← size_ofSubobject rank, (subobjectRank_mono le_top).antisymm (full n ⊤), ← rk]
  simp only [top_sup_eq, sup_top_eq, size_top, size_bot, Nat.card_unique, Nat.cast_one] at one two ⊢
  linarith [size_modular degree Y' (auxiliaryTransform (X n)), dgr_le_of_le_of_rnk_le (le_inf le' le) (rk ▸ subobjectRank_mono inf_le_left)]

theorem Shallow.exists_mono (h : Shallow ξ I) (l : ∀ n, act (I n) ⊤ ≤ X n) :
    ∃ (E : _) (f : E ⟶ F), (∀ n, Mono (f.hom n)) ∧ ∀ n, (im fun _ => f.hom n) = X n :=
  ⟨⟨_, h.tame (X := fun n => auxiliaryTransform.symm (X n)) (by simpa)⟩, ObjectProperty.homMk fun n => (auxiliaryTransform.symm (X n)).arrow,
    fun _ => Subobject.arrow_mono _, fun _ => auxiliaryTransform.apply_symm_apply _⟩

namespace LimitCategory
variable (Λ : LimitCategory C ξ)

/-- Exactly in the construction of bounded colength. See `Cat.LimitCategory.Exactly.le`. -/
inductive Exactly : (∀ n, SumSubobject (F.obj n) Unit) → SumSubobject (Λ.lim.obj F) Unit → Prop
  | mk {E : TameSeq C ξ} (f : E ⟶ F) : (∀ n, Mono (f.hom n)) → Exactly (fun n => im fun _ => f.hom n) (im fun _ => Λ.lim.map f)

/-- Predicate for bounded colength used in `Cat.LimitCategory.IdealTo.act`, `Cat.LimitCategory.IdealTo.mul`. -/
def IdealTo (I : ∀ n, UnitSubobject (C n)) (J : UnitSubobject Λ.D) : Prop := ∃ Y, Λ.Exactly (F := 𝟙_ _) I Y ∧ push (Functor.OplaxMonoidal.η Λ.lim) Y = J

variable {Λ} {Y Y' : SumSubobject (Λ.lim.obj F) Unit} {J J' : UnitSubobject Λ.D}

theorem Exactly.top : Λ.Exactly (F := F) (fun _ => ⊤) ⊤ := by
  have := Exactly.mk (Λ := Λ) (𝟙 F) fun n => inferInstanceAs (Mono (𝟙 _))
  rwa [funext fun n => show (im fun _ => (𝟙 F : F ⟶ F).hom n) = ⊤ from im_epi (𝟙 _), im_epi] at this

theorem Exactly.le {X'} (h : Λ.Exactly X Y) (k : Λ.Exactly X' Y') (l : X ≤ X') : Y ≤ Y' := by
  obtain ⟨⟨f, -⟩, ⟨g, m⟩⟩ := And.intro h k
  obtain ⟨u, rfl⟩ := exists_termwise_lift m l
  exact im_le_im _ fun _ => Λ.lim.map_comp ..

theorem Exactly.tendsto (h : Λ.Exactly X Y) :
    Tendsto (fun n => rnk (X n)) (hyperfilter ℕ) (𝓝 (rnk Y)) ∧ Tendsto (fun n => dgr (X n) / (ξ n).exp) (hyperfilter ℕ) (𝓝 (dgr Y)) := by
  obtain @⟨E, f, m⟩ := h
  have t := Λ.tendsto_rank f
  simp only [← size_ofSubobject rank, img_top, ofSubobject_imageSubobject, size_im _ (ev_unit_inj (f.hom _))] at t ⊢
  have k := excess_im (fun _ : Unit => Λ.lim.map f) ⊥
  rw [excess_of_ge bot_le, tendsto_nhds_unique t (Λ.tendsto_rank_obj E), size_bot, size_ofSubobject, sub_right_inj] at k
  rw [size_im degree ((injective_iff_map_eq_zero _).2 fun a e => mem_bot.1 (Λ.bundle E _ k.symm ▸ mem_back.2 (by simpa using e)))]
  exact ⟨t, Λ.tendsto_degree E⟩

theorem Exactly.sup (h : Λ.Exactly X Y) (s : Shallow ξ I) (l : ∀ n, act (I n) ⊤ ≤ X n) (g : E ⟶ F) :
    Λ.Exactly (fun n => (im fun _ => g.hom n) ⊔ X n) ((im fun _ => Λ.lim.map g) ⊔ Y) := by
  obtain @⟨G, f, m⟩ := h
  have c {E F G : TameSeq C ξ} (f : E ⟶ F) (g : F ⟶ G) n a : el (g.hom n) (el (f.hom n) a) = el ((f ≫ g).hom n) a := (elementMap_comp₂ ..).symm
  obtain ⟨T, t, mt, et⟩ := s.exists_mono fun n => (l n).trans (le_sup_right (a := im fun _ => g.hom n))
  obtain ⟨K, k, mk, ek⟩ := s.exists_mono (X := fun n => auxiliaryTransform (back (fun _ : Unit => g.hom n) (im fun _ => f.hom n))) fun n x h =>
    mem_ofSubobject_iff.2 (mem_back.2 (l n (act_mono le_rfl le_top ((push_act ..).le (mem_push.2 ⟨x, h, rfl⟩)))))
  obtain ⟨k', ek'⟩ := exists_termwise_lift (g := k ≫ g) m fun n => im_le.2 fun a =>
    (ev_comp (k.hom n) ..).symm ▸ mem_back.1 (mem_ofSubobject_iff.1 ((ek n).le (ev_mem _ a)))
  have et' n := (et n).trans (sup_map (term n) (fun _ => g) fun _ => f)
  obtain ⟨e, ee⟩ := exists_termwise_lift (g := biprod.desc g f) mt fun n => (et' n).ge
  have := (Λ.exact (biprod.lift k (-k')) e fun n => ?_).2.epi_g
  · rw [← funext et, sup_map, ← ee, im_eq_im (Λ.lim.map e) fun _ => Λ.lim.map_comp ..]; exact .mk t mt
  refine (shortComplex_exact_of_exact_el fun a => ?_).imp fun _ x => .mk' x (mono_of_mono_fac (h := k.hom n) (congrArg (·.hom n) (biprod.lift_fst k (-k'))))
    (epi_iff.2 fun a => (mem_im.1 ((et' n).le (ev_mem _ a))).imp fun b h => el_injective₂ (t.hom n) (by rw [c, ee]; exact congrFun h ()))
  rw [← el_eq_zero_iff (t.hom n), c, ee]
  refine ⟨fun h => ?_, by rintro ⟨a, rfl⟩; rw [c, biprod.lift_desc, Preadditive.neg_comp, ek', add_neg_cancel]; exact elementMap_zero a⟩
  rw [biprod.desc_eq, add_term, elementMap_add, ← c, ← c, add_eq_zero_iff_eq_neg, ← map_neg] at h
  obtain ⟨b, eb⟩ := mem_im.1 ((ek n).ge ((mem_ofSubobject_iff (x := fun _ => _)).2 (mem_back.2 (mem_im.2 ⟨_, funext fun _ => h.symm⟩))))
  have eb : el (k.hom n) b = _ := congrFun eb ()
  rw [← eb, c, ← ek', ← c, (el_injective₂ _).eq_iff] at h
  refine ⟨b, ?_⟩
  rw [biprod.lift_eq, Preadditive.neg_comp, ← Preadditive.comp_neg, add_term, elementMap_add, ← c, ← c, eb, h, map_neg, add_neg_eq_iff_eq_add, c, c]
  exact .trans (congrArg (fun f : E ⊞ G ⟶ E ⊞ G => el (f.hom n) a) (show _ = 𝟙 _ + biprod.snd ≫ (-biprod.inr) by simp [← biprod.total]))
    ((elementMap_add ..).trans (congrArg (· + _) (elementMap_id a)))

theorem IdealTo.act (i : Λ.IdealTo I J) (h : Λ.Exactly X Y) : Λ.Exactly (fun n => act (I n) (X n)) (act J Y) := by
  obtain ⟨⟨_, @⟨E, f, m⟩, rfl⟩, @⟨G, g, m'⟩⟩ := And.intro i h
  convert Exactly.mk (Λ := Λ) (f ▷ G ≫ (λ_ G).hom ≫ g) fun n => ?_ using 1
  · exact funext fun n => im_act ..
  · rw [push_im, im_act]
    exact (im_eq_im (Functor.OplaxMonoidal.δ Λ.lim E G) (by simp)).symm
  have := Rules.left_exact (G.2.1 n)
  have := preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight (G.obj n))
  exact mono_comp' ((tensorRight (G.obj n)).map_mono (f.hom n)) (mono_comp (λ_ (G.obj n)).hom (g.hom n))

theorem IdealTo.mul {I'} (i : Λ.IdealTo I J) : Λ.IdealTo I' J' → Λ.IdealTo (I * I') (J * J') :=
  fun ⟨_, h, e⟩ => ⟨_, i.act h, e ▸ push_act ..⟩

theorem IdealTo.unique : Λ.IdealTo I J → Λ.IdealTo I J' → J = J' := by
  rintro ⟨_, h, rfl⟩ ⟨_, k, rfl⟩; rw [(h.le k le_rfl).antisymm (k.le h le_rfl)]

theorem IdealTo.tendsto : Λ.IdealTo I J →
    Tendsto (fun n => rnk (I n)) (hyperfilter ℕ) (𝓝 (rnk J)) ∧ Tendsto (fun n => dgr (I n) / (ξ n).exp) (hyperfilter ℕ) (𝓝 (dgr J)) := by
  rintro ⟨_, h, rfl⟩; simpa only [size_push] using! h.tendsto

theorem IdealTo.sup {I'} (s : Shallow ξ I) : Λ.IdealTo I' J' → Λ.IdealTo I J → Λ.IdealTo (I' ⊔ I) (J' ⊔ J) := by
  rintro ⟨_, ⟨f, -⟩, rfl⟩ ⟨_, k, rfl⟩; exact ⟨_, k.sup s (fun n => (act_top (I n)).le) f, push_sup ..⟩

variable (Λ) in
theorem exists_idealTo (s : Shallow ξ I) : ∃ J, Λ.IdealTo I J :=
  have ⟨_, f, m, e⟩ := s.exists_mono (F := 𝟙_ _) fun n => (act_top (I n)).le
  ⟨_, im fun _ => Λ.lim.map f, by rw [← (funext e : _ = I)]; exact .mk f m, rfl⟩

end LimitCategory
end GaussianFoundations.Cat
